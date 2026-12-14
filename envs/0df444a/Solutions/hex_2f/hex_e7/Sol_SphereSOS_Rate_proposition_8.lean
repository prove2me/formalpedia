-- Prove2me | solution 1 for SphereSOS.Rate.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:25:01.150906+00:00
-- url     : https://prove2.me/submissions/8d061876-f850-4710-a78e-afb0043422cf

import Mathlib


namespace P2M_2fe79162

open Polynomial

variable (L : ℝ[X] →ₗ[ℝ] ℝ) (p : ℕ → ℝ[X])

lemma p_ne_zero (horth : ∀ i j, L (p i * p j) = if i = j then 1 else 0) (k : ℕ) : p k ≠ 0 := by
  intro h
  have := horth k k
  simp [h] at this

lemma span_lemma (hdeg : ∀ k, (p k).natDegree = k)
    (horth : ∀ i j, L (p i * p j) = if i = j then 1 else 0) :
    ∀ N : ℕ, ∀ f : ℝ[X], f.natDegree ≤ N →
      ∃ c : ℕ → ℝ, f = ∑ i ∈ Finset.range (N + 1), c i • p i := by
  intro N
  induction N with
  | zero =>
    intro f hf
    have hp0 : p 0 ≠ 0 := p_ne_zero L p horth 0
    have h0 : p 0 = C ((p 0).coeff 0) := eq_C_of_natDegree_eq_zero (hdeg 0)
    have hc0 : (p 0).coeff 0 ≠ 0 := by
      intro hc; apply hp0; rw [h0, hc, C_0]
    refine ⟨fun _ => f.coeff 0 / (p 0).coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    have hf0 : f = C (f.coeff 0) := eq_C_of_natDegree_le_zero hf
    calc f = C (f.coeff 0) := hf0
      _ = (f.coeff 0 / (p 0).coeff 0) • C ((p 0).coeff 0) := by
          rw [smul_C, smul_eq_mul, div_mul_cancel₀ _ hc0]
      _ = _ := by rw [← h0]
  | succ N ih =>
    intro f hf
    set q := p (N + 1) with hq
    have hq0 : q ≠ 0 := p_ne_zero L p horth (N + 1)
    have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
    set d := f.coeff (N + 1) / q.leadingCoeff with hd
    have hg : (f - d • q).natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [coeff_sub, coeff_smul, smul_eq_mul]
      rcases Nat.lt_or_ge (N + 1) m with h | h
      · have h1 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h)
        have h2 : q.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hq, hdeg]; exact h)
        rw [h1, h2]; ring
      · have hm' : m = N + 1 := by omega
        subst hm'
        have : q.coeff (N + 1) = q.leadingCoeff := by
          rw [leadingCoeff, hq, hdeg]
        rw [this, hd, div_mul_cancel₀ _ hlc, sub_self]
    obtain ⟨c, hc⟩ := ih (f - d • q) hg
    refine ⟨fun i => if i = N + 1 then d else c i, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ i ∈ Finset.range (N + 1), (if i = N + 1 then d else c i) • p i =
        ∑ i ∈ Finset.range (N + 1), c i • p i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
    rw [hsum, ← hc]
    exact (sub_add_cancel f (d • q)).symm

lemma coeff_lemma (horth : ∀ i j, L (p i * p j) = if i = j then 1 else 0)
    (N : ℕ) (c : ℕ → ℝ) (k : ℕ) (hk : k ≤ N) :
    L (p k * ∑ i ∈ Finset.range (N + 1), c i • p i) = c k := by
  rw [Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  rw [if_pos (by omega)]

lemma expansion (hdeg : ∀ k, (p k).natDegree = k)
    (horth : ∀ i j, L (p i * p j) = if i = j then 1 else 0)
    (N : ℕ) (f : ℝ[X]) (hf : f.natDegree ≤ N) :
    f = ∑ i ∈ Finset.range (N + 1), L (p i * f) • p i := by
  obtain ⟨c, hc⟩ := span_lemma L p hdeg horth N f hf
  conv_lhs => rw [hc]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hc, coeff_lemma L p horth N c i (by omega)]

end P2M_2fe79162

namespace P2M_2fe79162

open Polynomial

variable (L : ℝ[X] →ₗ[ℝ] ℝ) (p : ℕ → ℝ[X])

lemma core (hdeg : ∀ k, (p k).natDegree = k)
    (horth : ∀ i j, L (p i * p j) = if i = j then 1 else 0) (ℓ : ℕ) :
    (Matrix.of fun i j : Fin (ℓ + 1) => L (p i * (X * p j))).charpoly =
      p (ℓ + 1) * C (p (ℓ + 1)).leadingCoeff⁻¹ := by
  classical
  set q := p (ℓ + 1) with hq_def
  have hq0 : q ≠ 0 := p_ne_zero L p horth (ℓ + 1)
  let pb := AdjoinRoot.powerBasis hq0
  haveI : Module.Finite ℝ (AdjoinRoot q) := pb.finite
  have hfin : Module.finrank ℝ (AdjoinRoot q) = ℓ + 1 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hq_def, hdeg]
  have hli : LinearIndependent ℝ (fun i : Fin (ℓ + 1) => AdjoinRoot.mk q (p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 : AdjoinRoot.mk q (∑ i : Fin (ℓ + 1), g i • p i) = 0 := by
      rw [map_sum]
      simpa [AdjoinRoot.smul_mk] using hg
    rw [AdjoinRoot.mk_eq_zero] at h1
    have h2 : (∑ i : Fin (ℓ + 1), g i • p i) = 0 := by
      apply Polynomial.eq_zero_of_dvd_of_natDegree_lt h1
      rw [hq_def, hdeg]
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := ℓ) _ _ ?_)
        (Nat.lt_succ_self ℓ)
      intro i _
      refine (Polynomial.natDegree_smul_le _ _).trans ?_
      rw [hdeg]; omega
    have h3 := congrArg (fun f => L (p k * f)) h2
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, horth, smul_eq_mul, mul_ite,
      mul_one, mul_zero, map_zero, Fin.val_inj] at h3
    simpa using h3
  let B : Module.Basis (Fin (ℓ + 1)) ℝ (AdjoinRoot q) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfin])
  have hB : ∀ i, B i = AdjoinRoot.mk q (p i) := fun i => by
    simp [B]
  have hmat : LinearMap.toMatrix B B (Algebra.lmul ℝ (AdjoinRoot q) (AdjoinRoot.root q)) =
      Matrix.of fun i j : Fin (ℓ + 1) => L (p i * (X * p j)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', hB j, ← AdjoinRoot.mk_X, ← map_mul]
    have hexp := expansion L p hdeg horth (ℓ + 1) (X * p j) (by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X, hdeg]; omega)
    rw [hexp, map_sum, Finset.sum_range_succ]
    simp only [← AdjoinRoot.smul_mk]
    rw [← hq_def, AdjoinRoot.mk_self, smul_zero, add_zero,
      Finset.sum_range (fun i => L (p i * (X * p j)) • AdjoinRoot.mk q (p i))]
    simp_rw [← hB]
    rw [B.repr_sum_self]
    simp
  rw [← hmat, LinearMap.charpoly_toMatrix,
    ← LinearMap.charpoly_toMatrix (Algebra.lmul ℝ (AdjoinRoot q) (AdjoinRoot.root q)) pb.basis,
    ← Algebra.leftMulMatrix_apply]
  have hgen : pb.gen = AdjoinRoot.root q := AdjoinRoot.powerBasis_gen hq0
  rw [← hgen, charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen hq0]

end P2M_2fe79162

theorem solution (a b α β : ℝ) (ℓ : ℕ) (hab : a < b) (w : ℝ → ℝ)
    (hw : ∀ t ∈ Set.Ioo a b, 0 < w t)
    (p : ℕ → Polynomial ℝ)
    (hdeg : ∀ k, (p k).natDegree = k)
    (horth : ∀ i j, ∫ t in a..b, (p i).eval t * (p j).eval t * w t = if i = j then 1 else 0) :
    (Matrix.charpoly (fun i j : Fin (ℓ + 1) =>
        ∫ t in a..b, (p i).eval t * (p j).eval t * (α + β * t) * w t)) =
      ((p (ℓ + 1)).roots.map (fun x => Polynomial.X - Polynomial.C (α + β * x))).prod := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, p 0 = Polynomial.C c :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (hdeg 0)⟩
  have h00 := horth 0 0
  simp only [if_true] at h00
  have hint0 : IntervalIntegrable (fun t => (p 0).eval t * (p 0).eval t * w t)
      MeasureTheory.volume a b :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [h00]; norm_num)
  have hcc : c * c ≠ 0 := by
    intro hcc
    rw [hc] at h00
    simp only [Polynomial.eval_C] at h00
    simp only [hcc, zero_mul, intervalIntegral.integral_zero] at h00
    norm_num at h00
  have hwint : IntervalIntegrable w MeasureTheory.volume a b := by
    have h := hint0.const_mul (c * c)⁻¹
    have heq : (fun t => (c * c)⁻¹ * ((p 0).eval t * (p 0).eval t * w t)) = w := by
      have hc0 : c ≠ 0 := fun h => hcc (by rw [h, zero_mul])
      funext t; rw [hc, Polynomial.eval_C]; field_simp
    rwa [heq] at h
  have hint : ∀ f : Polynomial ℝ,
      IntervalIntegrable (fun t => f.eval t * w t) MeasureTheory.volume a b :=
    fun f => hwint.continuousOn_mul (Polynomial.continuous f).continuousOn
  let L : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t in a..b, f.eval t * w t
      map_add' := fun f g => by
        simp only [Polynomial.eval_add, add_mul]
        exact intervalIntegral.integral_add (hint f) (hint g)
      map_smul' := fun r f => by
        simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact intervalIntegral.integral_const_mul r _ }
  have hL : ∀ f, L f = ∫ t in a..b, f.eval t * w t := fun f => rfl
  have horth' : ∀ i j, L (p i * p j) = if i = j then 1 else 0 := by
    intro i j
    rw [hL, ← horth i j]
    congr 1; funext t; rw [Polynomial.eval_mul]
  have hcore := P2M_2fe79162.core L p hdeg horth' ℓ
  set G := Matrix.of fun i j : Fin (ℓ + 1) => L (p i * (Polynomial.X * p j)) with hG
  have hH : G.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, hG, Matrix.of_apply, star_trivial]
    congr 1; ring
  have hM : ((fun i j : Fin (ℓ + 1) =>
        ∫ t in a..b, (p i).eval t * (p j).eval t * (α + β * t) * w t) :
          Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) =
      α • (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) + β • G := by
    ext i j
    have h1 : (∫ t in a..b, (p i).eval t * (p j).eval t * (α + β * t) * w t) =
        L (α • (p i * p j) + β • (p i * (Polynomial.X * p j))) := by
      rw [hL]; congr 1; funext t
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_smul,
        Polynomial.eval_X, smul_eq_mul]
      ring
    rw [h1, map_add, map_smul, map_smul, horth']
    simp [Matrix.one_apply, hG, Fin.val_inj]
  rw [hM]
  have hq0 : p (ℓ + 1) ≠ 0 := P2M_2fe79162.p_ne_zero L p horth' (ℓ + 1)
  have hroots : (p (ℓ + 1)).roots = G.charpoly.roots := by
    rw [hcore, mul_comm, Polynomial.roots_C_mul]
    exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0)
  rw [hroots, hH.roots_charpoly_eq_eigenvalues, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  have hspec := hH.spectral_theorem
  set U := hH.eigenvectorUnitary
  set D : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ :=
    Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hD
  have h2 : α • (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) + β • G =
      Unitary.conjStarAlgAut ℝ _ U (α • 1 + β • D) := by
    rw [map_add, map_smul, map_smul, map_one, ← hspec]
  rw [h2, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]
  have h3 : α • (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) + β • D =
      Matrix.diagonal (fun i => α + β * hH.eigenvalues i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hD]
    · simp [hD, Matrix.one_apply, hij]
  rw [h3, Matrix.charpoly_diagonal]
  simp
