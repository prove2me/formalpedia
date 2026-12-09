-- Prove2me | solution 1 for Aliev2026.counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T18:36:40.733057+00:00
-- url     : https://prove2.me/submissions/e72d0613-a8b4-439e-a986-bfd869fcb2a7

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs


namespace Aliev2026
open Finset Polynomial

lemma eval_zero_basis {n : ℕ} (t : Fin n → ℝ) (k : Fin n) :
    (Lagrange.basis univ t k).eval 0 = lagrangeWeight t k := by
  unfold lagrangeWeight Lagrange.basis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_mul_inv, ← neg_sub (t j) (t k), inv_neg]
  ring

theorem moment_identity {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) {r : ℕ} (hr : r < n) :
    ∑ k, lagrangeWeight t k * t k ^ r = if r = 0 then 1 else 0 := by
  have hdeg : ((X : ℝ[X]) ^ r).degree < (univ : Finset (Fin n)).card := by
    rw [degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast hr
  have h := Lagrange.eq_interpolate (s := univ) (v := t) (ht.injOn) hdeg
  have h0 := congrArg (Polynomial.eval 0) h
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h0
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_zero_basis] at h0
  rw [show ∑ k, lagrangeWeight t k * t k ^ r = ∑ k, t k ^ r * lagrangeWeight t k by
    simp [mul_comm]]
  rw [← h0]
  split_ifs with h1 <;> simp [h1]

end Aliev2026



namespace Aliev2026
open Finset

lemma deriv_ridgeArg (D : Derivation ℚ ℝ ℝ) (t : ℝ) (ht : t ≠ 0) (hD : D t = 1 / t)
    (x : Fin 3 → ℝ) :
    D (ridgeArg t x) = x 1 / t + (D (x 0) + 2 * x 2) + t * D (x 1) + t ^ 2 * D (x 2) := by
  unfold ridgeArg
  rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hD]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem wild_identity (t : Fin 7 → ℝ) (ht : Function.Injective t) (h0 : ∀ k, t k ≠ 0)
    (D : Derivation ℚ ℝ ℝ) (hD : ∀ k, D (t k) = 1 / t k) (x : Fin 3 → ℝ) :
    ∑ k, wildProfile D t k (ridgeArg (t k) x) = target x := by
  set A := D (x 0) + 2 * x 2
  set B := D (x 1)
  set C := D (x 2)
  have hk : ∀ k, wildProfile D t k (ridgeArg (t k) x) =
      x 1 ^ 2 * (lagrangeWeight t k * t k ^ 0) + 2 * x 1 * A * (lagrangeWeight t k * t k ^ 1) +
      (A ^ 2 + 2 * x 1 * B) * (lagrangeWeight t k * t k ^ 2) +
      (2 * x 1 * C + 2 * A * B) * (lagrangeWeight t k * t k ^ 3) +
      (B ^ 2 + 2 * A * C) * (lagrangeWeight t k * t k ^ 4) +
      2 * B * C * (lagrangeWeight t k * t k ^ 5) + C ^ 2 * (lagrangeWeight t k * t k ^ 6) := by
    intro k
    unfold wildProfile
    rw [deriv_ridgeArg D (t k) (h0 k) (hD k) x]
    have := h0 k
    field_simp
    ring
  simp only [hk, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [moment_identity t ht (show 0 < 7 by norm_num), moment_identity t ht (show 1 < 7 by norm_num),
    moment_identity t ht (show 2 < 7 by norm_num), moment_identity t ht (show 3 < 7 by norm_num),
    moment_identity t ht (show 4 < 7 by norm_num), moment_identity t ht (show 5 < 7 by norm_num),
    moment_identity t ht (show 6 < 7 by norm_num)]
  unfold target
  norm_num

end Aliev2026

namespace Aliev2026
open Finset

lemma deriv_line_sum {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (g k))
    (c : Fin m → ℝ) :
    deriv (deriv (fun s => ∑ k, g k (c k * s))) 0 = ∑ k, c k ^ 2 * deriv (deriv (g k)) 0 := by
  have hd : ∀ k, Differentiable ℝ (g k) := fun k => (hg k).differentiable (by simp)
  have hd' : ∀ k, Differentiable ℝ (deriv (g k)) := fun k =>
    ((hg k).iterate_deriv 1).differentiable (by simp)
  have h1 : deriv (fun s => ∑ k, g k (c k * s)) = fun s => ∑ k, c k * deriv (g k) (c k * s) := by
    funext s
    rw [deriv_fun_sum (fun k _ => by have := hd k; fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv_comp_mul_left, smul_eq_mul]
  rw [h1, deriv_fun_sum (fun k _ => by have := hd' k; fun_prop)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [deriv_const_mul_field']
  rw [deriv_comp_mul_left, smul_eq_mul, mul_zero]
  ring

lemma no_smooth_core {m : ℕ} (t : Fin m → ℝ) (g : Fin m → ℝ → ℝ)
    (hg : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (g k)) (h : ∀ x, target x = ∑ k, g k (ridgeArg (t k) x)) :
    False := by
  have e1 : (fun s : ℝ => ∑ k, g k (t k * s)) = fun s => s ^ 2 := by
    funext s
    simpa [target, ridgeArg] using (h ![0, s, 0]).symm
  have e2 : (fun s : ℝ => ∑ k, g k ((1 + t k ^ 2) * s)) = fun _ => 0 := by
    funext s
    have := (h ![s, 0, s]).symm
    simp [target, ridgeArg] at this
    rw [← this]; exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have e3 : (fun s : ℝ => ∑ k, g k ((1 - t k ^ 2) * s)) = fun _ => 0 := by
    funext s
    have := (h ![s, 0, -s]).symm
    simp [target, ridgeArg] at this
    rw [← this]; exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have d1 := deriv_line_sum g hg t
  have d2 := deriv_line_sum g hg (fun k => 1 + t k ^ 2)
  have d3 := deriv_line_sum g hg (fun k => 1 - t k ^ 2)
  rw [e1] at d1
  rw [e2] at d2
  rw [e3] at d3
  have hsq : deriv (fun s : ℝ => s ^ 2) = fun s => 2 * s := by funext s; simp
  rw [hsq] at d1
  simp only [deriv_const'] at d1 d2 d3
  have key : ∑ k, (1 + t k ^ 2) ^ 2 * deriv (deriv (g k)) 0 -
      ∑ k, (1 - t k ^ 2) ^ 2 * deriv (deriv (g k)) 0 =
      4 * ∑ k, t k ^ 2 * deriv (deriv (g k)) 0 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← d2, ← d3, ← d1] at key
  norm_num at key

end Aliev2026

namespace Aliev2026
open Finset MeasureTheory

/-- No sum of continuous ridge functions along cone directions equals `x₂²` (the paper's claim is
for `C¹` profiles; continuity suffices after smoothing along `e₁`, since `aᵏ · e₁ = 1`). -/
theorem no_continuous_profiles {m : ℕ} (t : Fin m → ℝ) :
    ¬ IsRidgeSum t Continuous target := by
  rintro ⟨g, hg, h⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set φ := b.normed volume
  have hφc : Continuous φ := b.continuous_normed
  have hφs : HasCompactSupport φ := b.hasCompactSupport_normed
  let G : Fin m → ℝ → ℝ := fun k => convolution φ (g k) (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hG : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (G k) := fun k =>
    hφs.contDiff_convolution_left _ b.contDiff_normed (hg k).locallyIntegrable
  have hGe : ∀ k u, G k u = ∫ s, φ s * g k (u - s) := fun k u => by
    simp [G, convolution_def]
  apply no_smooth_core t G hG
  intro x
  simp only [hGe]
  have hint : ∀ k ∈ (univ : Finset (Fin m)),
      Integrable (fun s => φ s * g k (ridgeArg (t k) x - s)) volume := fun k _ =>
    (hφc.mul ((hg k).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hφs.mul_right)
  rw [← integral_finsetSum _ hint]
  have hpt : ∀ s, ∑ k, φ s * g k (ridgeArg (t k) x - s) = φ s * target x := by
    intro s
    rw [← Finset.mul_sum]
    congr 1
    have := h (x - Pi.single 0 s)
    have ht : target (x - Pi.single 0 s) = target x := by simp [target]
    rw [ht] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [ridgeArg]
    ring
  simp only [hpt]
  rw [integral_mul_const, b.integral_normed, one_mul]

theorem no_smooth_profiles {m : ℕ} (t : Fin m → ℝ) :
    ¬ IsRidgeSum t (fun g => ContDiff ℝ 1 g) target := by
  rintro ⟨g, hg, h⟩
  exact no_continuous_profiles t ⟨g, fun k => (hg k).continuous, h⟩

theorem no_polynomial_profiles {m : ℕ} (t : Fin m → ℝ) :
    ¬ IsRidgeSum t (fun g => ∃ p : Polynomial ℝ, ∀ u, g u = p.eval u) target := by
  rintro ⟨g, hg, h⟩
  refine no_continuous_profiles t ⟨g, fun k => ?_, h⟩
  obtain ⟨p, hp⟩ := hg k
  rw [show g k = fun u => p.eval u from funext hp]
  exact p.continuous

end Aliev2026

namespace Aliev2026
open Finset

lemma deriv_ratCast (D : Derivation ℚ ℝ ℝ) (q : ℚ) : D (q : ℝ) = 0 := by
  have := D.map_algebraMap q
  simpa using this

/-- A nonzero `ℚ`-derivation makes `v ↦ c D(v)²` discontinuous at every point (`c ≠ 0`). -/
theorem wild_nowhere_continuous (D : Derivation ℚ ℝ ℝ) (hD : D ≠ 0) {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    ¬ ContinuousAt (fun v => c * D v ^ 2) u := by
  intro hcont
  apply hD
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont |c| (abs_pos.2 hc)
  set R := |D u| + 1
  have hR : ∀ v, dist v u < δ → |D v| ≤ R := by
    intro v hv
    have h1 := hball hv
    rw [Real.dist_eq, ← mul_sub, abs_mul] at h1
    have h2 : |D v ^ 2 - D u ^ 2| < 1 := by
      by_contra hn; push Not at hn
      nlinarith [abs_pos.2 hc]
    have h3 : D v ^ 2 < (|D u| + 1) ^ 2 := by
      have := (abs_lt.1 h2).2
      nlinarith [sq_abs (D u), abs_nonneg (D u)]
    have := abs_lt_of_sq_lt_sq' h3 (by positivity)
    exact (abs_lt.2 this).le
  have hw : ∀ w, |w| < δ → |D w| ≤ 2 * R := by
    intro w hw
    have e : D w = D (u + w) - D u := by rw [map_add]; ring
    have a1 := hR (u + w) (by rw [Real.dist_eq]; simpa using hw)
    have a2 := hR u (by simpa using hδ)
    rw [e]
    calc |D (u + w) - D u| ≤ |D (u + w)| + |D u| := abs_sub _ _
      _ ≤ 2 * R := by linarith
  ext y
  simp only [Derivation.zero_apply]
  by_contra hy
  have hpos : 0 < |D y| := abs_pos.2 hy
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / |D y|)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y - δ / (n + 1) < y by
    have : 0 < δ / (n + 1) := div_pos hδ hn1
    linarith)
  set w : ℝ := (n + 1) * (y - q)
  have hwlt : |w| < δ := by
    have h0 : 0 < y - q := by linarith
    have h1 : y - q < δ / (n + 1) := by linarith
    rw [abs_of_pos (by positivity)]
    calc (n + 1) * (y - q) < (n + 1) * (δ / (n + 1)) := by gcongr
      _ = δ := by field_simp
  have hDw : D w = (n + 1) * D y := by
    have h1 : D ((n : ℝ) + 1) = 0 := by
      have := deriv_ratCast D ((n : ℚ) + 1); push_cast at this; exact this
    simp only [w, Derivation.leibniz, smul_eq_mul, map_sub, deriv_ratCast, h1]
    ring
  have := hw w hwlt
  rw [hDw, abs_mul, abs_of_pos hn1] at this
  have h4 : 2 * R / |D y| < n + 1 := by linarith
  rw [div_lt_iff₀ hpos] at h4
  linarith

/-- Section 2: a `ℚ`-derivation of `ℝ` vanishes at every real number algebraic over `ℚ`. -/
theorem derivation_algebraic (D : Derivation ℚ ℝ ℝ) {α : ℝ} (hα : IsAlgebraic ℚ α) : D α = 0 := by
  have hint : IsIntegral ℚ α := hα.isIntegral
  have hsep : (minpoly ℚ α).Separable := (minpoly.irreducible hint).separable
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ α)
  have h0 := D.map_aeval (minpoly ℚ α) α
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0.symm).resolve_left hne

end Aliev2026


namespace Aliev2026
open TrivSqZeroExt

lemma formallyEtale_aux {B : Set ℝ} (hB : IsTranscendenceBasis ℚ ((↑) : B → ℝ)) :
    let _ : Algebra (MvPolynomial B ℚ) ℝ := (MvPolynomial.aeval ((↑) : B → ℝ)).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial B ℚ) ℝ := by
  let : Algebra (MvPolynomial B ℚ) ℝ := (MvPolynomial.aeval ((↑) : B → ℝ)).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial B ℚ) ℝ) := hB.1
  let _ : Algebra (FractionRing (MvPolynomial B ℚ)) ℝ := (IsFractionRing.lift hinj).toAlgebra
  have _ : IsScalarTower (MvPolynomial B ℚ) (FractionRing (MvPolynomial B ℚ)) ℝ := IsScalarTower.of_algebraMap_eq
    (fun x => (IsFractionRing.lift_algebraMap hinj x).symm)
  have _ : Algebra.IsAlgebraic (MvPolynomial B ℚ) ℝ := by
    have := hB.isAlgebraic
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq hB.1.aevalEquiv (RingHom.id ℝ)
      hB.1.aevalEquiv.surjective Function.injective_id
      (RingHom.ext fun p => hB.1.algebraMap_aevalEquiv p)
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial B ℚ)) ℝ := Algebra.IsAlgebraic.extendScalars (R := (MvPolynomial B ℚ))
    (IsFractionRing.injective (MvPolynomial B ℚ) (FractionRing (MvPolynomial B ℚ)))
  have _ : Algebra.IsSeparable (FractionRing (MvPolynomial B ℚ)) ℝ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial B ℚ)) ℝ := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial B ℚ)) ℝ
  have _ : Algebra.FormallyEtale (MvPolynomial B ℚ) (FractionRing (MvPolynomial B ℚ)) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial B ℚ))
  exact Algebra.FormallyEtale.comp (MvPolynomial B ℚ) (FractionRing (MvPolynomial B ℚ)) ℝ

lemma exists_derivation_basis {B : Set ℝ} (hB : IsTranscendenceBasis ℚ ((↑) : B → ℝ)) (d' : B → ℝ) : ∃ D : Derivation ℚ ℝ ℝ, ∀ b : B, D b = d' b := by
  let : Algebra (MvPolynomial B ℚ) ℝ := (MvPolynomial.aeval ((↑) : B → ℝ)).toRingHom.toAlgebra
  have hE : Algebra.FormallyEtale (MvPolynomial B ℚ) ℝ := formallyEtale_aux hB
  have hS : Algebra.FormallySmooth (MvPolynomial B ℚ) ℝ := inferInstance
  let ψ : (MvPolynomial B ℚ) →ₐ[ℚ] TrivSqZeroExt ℝ ℝ :=
    MvPolynomial.aeval (fun b => inl (b : ℝ) + inr (d' b))
  let : Algebra (MvPolynomial B ℚ) (TrivSqZeroExt ℝ ℝ) := ψ.toRingHom.toAlgebra
  have hfst : ∀ p, (ψ p).fst = MvPolynomial.aeval ((↑) : B → ℝ) p := by
    intro p
    have : (fstHom ℚ ℝ ℝ).comp ψ = MvPolynomial.aeval ((↑) : B → ℝ) :=
      MvPolynomial.algHom_ext fun b => by simp [ψ]
    exact AlgHom.congr_fun this p
  let g : TrivSqZeroExt ℝ ℝ →ₐ[(MvPolynomial B ℚ)] ℝ :=
    { (fstHom ℚ ℝ ℝ : TrivSqZeroExt ℝ ℝ →+* ℝ) with
      commutes' := fun p => hfst p }
  have hgs : Function.Surjective g := fun r => ⟨inl r, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (g : TrivSqZeroExt ℝ ℝ →+* ℝ)) := by
    have hk : RingHom.ker (g : TrivSqZeroExt ℝ ℝ →+* ℝ) = kerIdeal ℝ ℝ := by
      ext x
      simp only [RingHom.mem_ker, kerIdeal]
      rfl
    rw [hk]
    exact ⟨2, by rw [kerIdeal_sq]; rfl⟩
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (MvPolynomial B ℚ) ℝ) g hgs hnil
  have hL : ∀ r, (L r).fst = r := fun r =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (MvPolynomial B ℚ) ℝ) g hgs hnil r
  let D0 : ℝ →+ ℝ := (sndHom ℝ ℝ).toAddMonoidHom.comp L.toRingHom.toAddMonoidHom
  refine ⟨Derivation.mk' D0.toRatLinearMap fun a b => ?_, fun b => ?_⟩
  · change (L (a * b)).snd = a * (L b).snd + b * (L a).snd
    rw [map_mul, snd_mul, hL, hL]
    simp [mul_comm]
  · change (L (b : ℝ)).snd = d' b
    have h1 : (b : ℝ) = algebraMap (MvPolynomial B ℚ) ℝ (MvPolynomial.X b) := by
      change (b : ℝ) = MvPolynomial.aeval ((↑) : B → ℝ) (MvPolynomial.X b)
      simp
    rw [h1, L.commutes]
    change (ψ (MvPolynomial.X b)).snd = d' b
    simp [ψ]
theorem lemma_2_1 {r : ℕ} (t : Fin r → ℝ) (ht : AlgebraicIndependent ℚ t) (d : Fin r → ℝ) :
    ∃ D : Derivation ℚ ℝ ℝ, ∀ i, D (t i) = d i := by
  have hs : AlgebraicIndepOn ℚ id (Set.range t) := ht.to_subtype_range
  obtain ⟨B, hsB, hB⟩ := exists_isTranscendenceBasis_superset hs
  classical
  let d' : B → ℝ := fun b => if h : ∃ i, t i = b then d h.choose else 0
  obtain ⟨D, hD⟩ := exists_derivation_basis hB d'
  refine ⟨D, fun i => ?_⟩
  have hmem : t i ∈ B := hsB ⟨i, rfl⟩
  have := hD ⟨t i, hmem⟩
  rw [this]
  have hex : ∃ j, t j = (⟨t i, hmem⟩ : B) := ⟨i, rfl⟩
  simp only [d', dif_pos hex]
  congr 1
  exact ht.injective hex.choose_spec
end Aliev2026


namespace Aliev2026
open Cardinal

/-- There are seven real numbers algebraically independent over `ℚ`. -/
theorem exists_algIndep_seven : ∃ t : Fin 7 → ℝ, AlgebraicIndependent ℚ t := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hinf : Infinite B := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    rcases isEmpty_or_nonempty B with hE | hN
    · have : Algebra.IsAlgebraic ℚ ℝ := (hB.isEmpty_iff_isAlgebraic).1 hE
      have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
      rw [mk_real, Cardinal.mkRat, max_self] at h
      exact absurd h (not_le.2 aleph0_lt_continuum)
    · have h := hB.lift_cardinalMk_eq_max_lift
      simp only [lift_id, mk_real, Cardinal.mkRat] at h
      have hB0 : #B ≤ ℵ₀ := (lt_aleph0_of_finite B).le
      have h2 : max (max ℵ₀ #{ x // x ∈ B }) ℵ₀ = ℵ₀ :=
        by rw [max_eq_left (show #{ x // x ∈ B } ≤ ℵ₀ from hB0), max_self]
      rw [h2] at h
      exact absurd h aleph0_lt_continuum.ne'
  let e : ℕ ↪ B := Infinite.natEmbedding B
  have hinjf : Function.Injective (fun i : Fin 7 => e i.val) := fun i j h =>
    Fin.ext (e.injective h)
  exact ⟨_, hB.1.comp _ hinjf⟩

end Aliev2026

namespace Aliev2026
open Finset Matrix

/-- Affine functions are sums of affine ridge functions along any three of the directions. -/
theorem affine_is_ridge_sum (t : Fin 7 → ℝ) (ht : Function.Injective t) (c₀ c₁ c₂ c₃ : ℝ) :
    IsRidgeSum t (fun g => ∃ β γ : ℝ, ∀ u, g u = β * u + γ)
      (fun x => c₀ + c₁ * x 0 + c₂ * x 1 + c₃ * x 2) := by
  let t3 : Fin 3 → ℝ := ![t 0, t 1, t 2]
  have hinj : Function.Injective t3 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [t3] at h ⊢ <;>
      exact absurd (ht h) (by decide)
  let V := Matrix.vandermonde t3
  have hdet : IsUnit V.transpose.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.2 hinj
  let β : Fin 3 → ℝ := V.transpose⁻¹ *ᵥ ![c₁, c₂, c₃]
  have hβ : V.transpose *ᵥ β = ![c₁, c₂, c₃] := by
    simp only [β, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have e : ∀ j : Fin 3, ∑ i, t3 i ^ (j : ℕ) * β i = ![c₁, c₂, c₃] j := by
    intro j
    rw [← hβ]
    simp [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [Fin.sum_univ_three, t3] at e0 e1 e2
  refine ⟨![fun u => β 0 * u + c₀, fun u => β 1 * u, fun u => β 2 * u, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 0], ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨β 0, c₀, fun _ => rfl⟩
    · exact ⟨β 1, 0, fun u => by simp⟩
    · exact ⟨β 2, 0, fun u => by simp⟩
    all_goals exact ⟨0, 0, fun u => by simp⟩
  · intro x
    simp only [Fin.sum_univ_seven, ridgeArg]
    simp
    linear_combination (-(x 0)) * e0 - x 1 * e1 - x 2 * e2

lemma lagrangeWeight_ne_zero {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t)
    (h0 : ∀ k, t k ≠ 0) (k : Fin n) : lagrangeWeight t k ≠ 0 := by
  unfold lagrangeWeight
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hjk : j ≠ k := Finset.ne_of_mem_erase hj
  exact div_ne_zero (h0 j) (sub_ne_zero.2 (fun h => hjk (ht h)))

/-- Section 3: for seven algebraically independent `t_k`, `x₂²` is a sum of nowhere continuous
ridge functions along `aᵏ = (1, t_k, t_k²)`, but not a sum of `C¹` ridge functions. -/
theorem counterexample_arch (t : Fin 7 → ℝ) (ht : AlgebraicIndependent ℚ t) :
    IsRidgeSum t (fun g => ∀ u, ¬ ContinuousAt g u) target ∧
      ¬ IsRidgeSum t (fun g => ContDiff ℝ 1 g) target := by
  have hinj : Function.Injective t := ht.injective
  have h0 : ∀ k, t k ≠ 0 := ht.ne_zero
  obtain ⟨D, hD⟩ := lemma_2_1 t ht (fun k => 1 / t k)
  have hDne : D ≠ 0 := by
    intro hz
    have := hD 0
    rw [hz, Derivation.zero_apply] at this
    exact one_div_ne_zero (h0 0) this.symm
  refine ⟨⟨fun k => wildProfile D t k, fun k u => ?_, fun x =>
    (wild_identity t hinj h0 D hD x).symm⟩, no_smooth_profiles t⟩
  have hc : lagrangeWeight t k * t k ^ 2 ≠ 0 :=
    mul_ne_zero (lagrangeWeight_ne_zero t hinj h0 k) (pow_ne_zero 2 (h0 k))
  exact wild_nowhere_continuous D hDne hc u

/-- The smoothness problem of Buhmann and Pinkus has a negative answer. -/
theorem smoothness_problem_negative :
    ∃ t : Fin 7 → ℝ, AlgebraicIndependent ℚ t ∧
      IsRidgeSum t (fun g => ∀ u, ¬ ContinuousAt g u) target ∧
      ¬ IsRidgeSum t (fun g => ContDiff ℝ 1 g) target := by
  obtain ⟨t, ht⟩ := exists_algIndep_seven
  exact ⟨t, ht, counterexample_arch t ht⟩

end Aliev2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Aliev2026 in
theorem solution (t : Fin 7 → ℝ) (ht : AlgebraicIndependent ℚ t) :
    IsRidgeSum t (fun g => ∀ u, ¬ ContinuousAt g u) target ∧
      ¬ IsRidgeSum t (fun g => ContDiff ℝ 1 g) target := by
  apply Aliev2026.counterexample_arch <;> assumption
