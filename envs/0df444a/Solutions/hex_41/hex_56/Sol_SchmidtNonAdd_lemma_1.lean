-- Prove2me | solution 1 for SchmidtNonAdd.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:40:44.600931+00:00
-- url     : https://prove2.me/submissions/bea6ae62-da3c-4a46-b803-d01d1c9f0bf7

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology SchmidtNonAdd
open scoped Matrix ComplexOrder

noncomputable section

private def omegaD (d : ℕ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) / (d : ℂ))

private lemma exp_eq_omegaD_pow (d : ℕ) (j k : Fin d) :
    Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ)) =
      (omegaD d) ^ ((j : ℕ) * (k : ℕ)) := by
  unfold omegaD
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma omegaD_pow_d (d : ℕ) (hd : 1 ≤ d) : (omegaD d) ^ d = 1 := by
  unfold omegaD
  rw [← Complex.exp_nat_mul]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (d : ℂ) * (-(2 * Real.pi * Complex.I) / (d : ℂ)) = -(2 * Real.pi * Complex.I) := by
    field_simp [hd']
  rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma isPrimitiveRoot_omegaD {p : ℕ} (hp : p.Prime) : IsPrimitiveRoot (omegaD p) p := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨omegaD_pow_d p hp.one_le, fun l hl => ?_⟩
  unfold omegaD at hl
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hl
  obtain ⟨n, hn⟩ := hl
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (l : ℂ) * (-(2 * Real.pi * Complex.I) / (p : ℂ)) =
      (-(l : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I) := by ring
  rw [h1] at hn
  have h2 : -(l : ℂ) / (p : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hn
  have h3 : -(l : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp').mp h2
  have h4 : -(l : ℤ) = n * (p : ℤ) := by exact_mod_cast h3
  have hdvd : (p : ℤ) ∣ (l : ℤ) := by
    refine ⟨-n, ?_⟩
    linarith
  exact Int.natCast_dvd_natCast.mp hdvd

private lemma coherenceRankVec_linear_comb (d : ℕ) (a : Fin d → ℂ) :
    coherenceRankVec (∑ k : Fin d, a k • phiK d k) =
      (Finset.univ.filter fun i : Fin d => a i ≠ 0).card +
      (Finset.univ.filter fun j : Fin d =>
        ∑ k : Fin d, a k * (omegaD d) ^ ((j : ℕ) * (k : ℕ)) ≠ 0).card := by
  let c : ℂ := ((1 / Real.sqrt (d + 1) : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt (d + 1) := Real.sqrt_pos.mpr (by positivity)
    simp only [c]
    exact_mod_cast (div_ne_zero one_ne_zero hpos.ne')
  let v : Fin d ⊕ Fin d → ℂ := ∑ k : Fin d, a k • phiK d k
  have hv_inl : ∀ i : Fin d, v (Sum.inl i) = c * a i := by
    intro i
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiK, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c, mul_comm]
  have hv_inr : ∀ j : Fin d, v (Sum.inr j) =
      c * ∑ k : Fin d, a k * (omegaD d) ^ ((j : ℕ) * (k : ℕ)) := by
    intro j
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiK, exp_eq_omegaD_pow,
      Finset.mul_sum, c]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsupp : Function.support v = ↑(Finset.univ.filter fun x : Fin d ⊕ Fin d => v x ≠ 0) := by
    ext x; simp [Function.mem_support]
  unfold coherenceRankVec
  rw [show (∑ k : Fin d, a k • phiK d k) = v from rfl, hsupp, Set.ncard_coe_finset]
  have hcard : (Finset.univ.filter fun x : Fin d ⊕ Fin d => v x ≠ 0).card =
      ∑ x : Fin d ⊕ Fin d, if v x ≠ 0 then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hcard, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
  congr 1
  · congr 1; ext i; simp [hv_inl, hc_ne]
  · congr 1; ext j; simp [hv_inr, hc_ne]

/-! ### Chebotarev's theorem via Vandermonde divisibility -/

private lemma mv_X_sub_X_dvd_of_eval_eq_zero {m : ℕ} {a b : Fin m} (hab : a < b)
    (G : MvPolynomial (Fin m) ℤ)
    (hG : MvPolynomial.aeval
      (fun k : Fin m => if k = b then (MvPolynomial.X a : MvPolynomial (Fin m) ℤ)
        else MvPolynomial.X k) G = 0) :
    (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin m) ℤ) ∣ G := by
  let e : Fin m ≃ Option {k : Fin m // k ≠ b} :=
    { toFun := fun k => if h : k = b then none else some ⟨k, h⟩
      invFun := Option.elim' b Subtype.val
      left_inv := fun k => by by_cases h : k = b <;> simp [h]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some s => simp [s.2] }
  let φ : MvPolynomial (Fin m) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {k : Fin m // k ≠ b} ℤ) :=
    (MvPolynomial.renameEquiv ℤ e).trans (MvPolynomial.optionEquivLeft ℤ _)
  let r : MvPolynomial {k : Fin m // k ≠ b} ℤ := MvPolynomial.X ⟨a, ne_of_lt hab⟩
  have hφ_b : φ (MvPolynomial.X b) = Polynomial.X := by
    simp [φ, e]
  have hφ_ne : ∀ (k : Fin m) (hk : k ≠ b),
      φ (MvPolynomial.X k) = Polynomial.C (MvPolynomial.X ⟨k, hk⟩) := by
    intro k hk
    simp [φ, e, hk]
  have hφ_a : φ (MvPolynomial.X a) = Polynomial.C r := hφ_ne a (ne_of_lt hab)
  have hcomp : ∀ P : MvPolynomial (Fin m) ℤ,
      MvPolynomial.rename Subtype.val (Polynomial.eval r (φ P)) =
      MvPolynomial.aeval (fun k : Fin m => if k = b then (MvPolynomial.X a : MvPolynomial (Fin m) ℤ)
        else MvPolynomial.X k) P := by
    let lhs : MvPolynomial (Fin m) ℤ →+* MvPolynomial (Fin m) ℤ :=
      (MvPolynomial.rename Subtype.val).toRingHom.comp
        ((Polynomial.evalRingHom r).comp φ.toRingHom)
    let rhs : MvPolynomial (Fin m) ℤ →+* MvPolynomial (Fin m) ℤ :=
      (MvPolynomial.aeval (fun k : Fin m =>
        if k = b then (MvPolynomial.X a : MvPolynomial (Fin m) ℤ) else MvPolynomial.X k)).toRingHom
    have heq : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp [lhs, rhs]
      · intro k
        by_cases hk : k = b
        · subst hk
          simp [lhs, rhs, hφ_b, r]
        · simp [lhs, rhs, hφ_ne k hk, hk]
    intro P
    exact RingHom.congr_fun heq P
  have heval0 : Polynomial.eval r (φ G) = 0 := by
    apply MvPolynomial.rename_injective Subtype.val Subtype.val_injective
    rw [map_zero, hcomp G, hG]
  have hdvd : (Polynomial.X - Polynomial.C r) ∣ φ G :=
    Polynomial.dvd_iff_isRoot.mpr heval0
  obtain ⟨H, hH⟩ := hdvd
  refine ⟨φ.symm H, ?_⟩
  apply φ.injective
  rw [map_mul, map_sub, hφ_b, hφ_a, AlgEquiv.apply_symm_apply, hH]

private lemma mv_X_ne_X {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin m) ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval fun k => if k = i then (1 : ℤ) else 0) h
  simp [hij.symm] at h1

private lemma mv_vandermonde_dvd_det {m : ℕ} (c : Fin m → ℕ) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
      (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin m) ℤ)) ∣
    Matrix.det (Matrix.of fun i j : Fin m =>
      (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (c j)) := by
  let D : MvPolynomial (Fin m) ℤ :=
    Matrix.det (Matrix.of fun i j : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (c j))
  let σ : Fin m → Fin m → MvPolynomial (Fin m) ℤ →+* MvPolynomial (Fin m) ℤ := fun a b =>
    (MvPolynomial.aeval (fun k : Fin m =>
      if k = b then (MvPolynomial.X a : MvPolynomial (Fin m) ℤ) else MvPolynomial.X k)).toRingHom
  have hσD : ∀ a b : Fin m, a < b → σ a b D = 0 := by
    intro a b hab
    change (σ a b) (Matrix.det _) = 0
    rw [RingHom.map_det]
    apply Matrix.det_zero_of_row_eq (ne_of_lt hab)
    ext j
    simp [σ, ne_of_lt hab]
  have hgen : ∀ (T : Finset (Fin m × Fin m)),
      (∀ p ∈ T, p.1 < p.2) →
      (∏ p ∈ T, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin m) ℤ)) ∣ D := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert q T hq ih =>
      intro hT
      have hq_lt : q.1 < q.2 := hT q (Finset.mem_insert_self q T)
      have hT_lt : ∀ p ∈ T, p.1 < p.2 := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      obtain ⟨G, hG⟩ := ih hT_lt
      have hσ_eq : σ q.1 q.2 D =
          (∏ p ∈ T, σ q.1 q.2 (MvPolynomial.X p.2 - MvPolynomial.X p.1)) * σ q.1 q.2 G := by
        rw [hG, map_mul, map_prod]
      rw [hσD q.1 q.2 hq_lt] at hσ_eq
      have hprod_ne : (∏ p ∈ T, σ q.1 q.2 (MvPolynomial.X p.2 - MvPolynomial.X p.1)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro p hp
        have hp_lt : p.1 < p.2 := hT_lt p hp
        have hp_ne_q : p ≠ q := fun h => hq (h ▸ hp)
        simp only [σ, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        by_cases h2 : p.2 = q.2
        · have h1_ne : p.1 ≠ q.2 := ne_of_lt (h2 ▸ hp_lt)
          have h1_ne' : p.1 ≠ q.1 := by
            intro heq
            apply hp_ne_q
            exact Prod.ext heq h2
          simp only [h2, h1_ne, ↓reduceIte]
          exact mv_X_ne_X h1_ne'.symm
        · by_cases h1 : p.1 = q.2
          · simp only [h2, h1, ↓reduceIte]
            exact mv_X_ne_X (ne_of_gt (lt_trans hq_lt (h1 ▸ hp_lt)))
          · simp only [h2, h1, ↓reduceIte]
            exact mv_X_ne_X (ne_of_gt hp_lt)
      have hσG : σ q.1 q.2 G = 0 := by
        rcases mul_eq_zero.mp hσ_eq.symm with h | h
        · exact (hprod_ne h).elim
        · exact h
      obtain ⟨H, hH⟩ := mv_X_sub_X_dvd_of_eval_eq_zero hq_lt G hσG
      refine ⟨H, ?_⟩
      rw [Finset.prod_insert hq, hG, hH]
      ring
  exact hgen _ (fun p hp => (Finset.mem_filter.mp hp).2)

private lemma poly_X_pow_sub_X_pow {a b : ℕ} (hab : a < b) :
    ((Polynomial.X : Polynomial ℤ) ^ b - Polynomial.X ^ a) =
      (Polynomial.X - 1) * (Polynomial.X ^ a * ∑ t ∈ Finset.range (b - a), Polynomial.X ^ t) := by
  have h1 : (Polynomial.X - 1 : Polynomial ℤ) * ∑ t ∈ Finset.range (b - a), Polynomial.X ^ t =
      Polynomial.X ^ (b - a) - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (Polynomial.X : Polynomial ℤ) (b - a)
  calc
    (Polynomial.X : Polynomial ℤ) ^ b - Polynomial.X ^ a
        = Polynomial.X ^ a * (Polynomial.X ^ (b - a) - 1) := by
          rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hab)]
    _ = Polynomial.X ^ a * ((Polynomial.X - 1) * ∑ t ∈ Finset.range (b - a), Polynomial.X ^ t) := by
          rw [h1]
    _ = (Polynomial.X - 1) * (Polynomial.X ^ a * ∑ t ∈ Finset.range (b - a), Polynomial.X ^ t) := by
          ring

private lemma cyclotomic_dvd_of_aeval_eq_zero {p : ℕ} (hp : p.Prime) {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (Q : Polynomial ℤ) (hQ : Polynomial.aeval ω Q = 0) :
    Polynomial.cyclotomic p ℤ ∣ Q := by
  let Φ : Polynomial ℤ := Polynomial.cyclotomic p ℤ
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic p ℤ
  let R : Polynomial ℤ := Q %ₘ Φ
  have hdiv : R + Φ * (Q /ₘ Φ) = Q := Polynomial.modByMonic_add_div Q Φ
  have hΦ_root : Polynomial.aeval ω Φ = 0 := by
    have h := hω.isRoot_cyclotomic hp.pos
    rw [Polynomial.IsRoot.def] at h
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simpa [Φ, Polynomial.map_cyclotomic] using h
  have hR_root : Polynomial.aeval ω R = 0 := by
    have h := congrArg (Polynomial.aeval ω) hdiv
    simp only [map_add, map_mul, hΦ_root, zero_mul, add_zero, hQ] at h
    exact h
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hΦ_ne1 : Φ ≠ 1 := by
      intro h1
      have hdeg1 := congrArg Polynomial.natDegree h1
      simp only [Φ, Polynomial.natDegree_cyclotomic, Polynomial.natDegree_one] at hdeg1
      have htot : Nat.totient p = p - 1 := Nat.totient_prime hp
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hdeg : R.natDegree < Φ.natDegree := Polynomial.natDegree_modByMonic_lt Q hΦ_monic hΦ_ne1
    let iQ : ℤ →+* ℚ := Int.castRingHom ℚ
    have hiQ : Function.Injective iQ := Int.cast_injective
    let RQ : Polynomial ℚ := R.map iQ
    let ΦQ : Polynomial ℚ := Polynomial.cyclotomic p ℚ
    have hΦQ_eq : Φ.map iQ = ΦQ := Polynomial.map_cyclotomic p iQ
    have hRQ_ne : RQ ≠ 0 := by
      intro h0
      exact hR_ne ((Polynomial.map_injective iQ hiQ) (by simpa [RQ] using h0))
    have hRQ_root : Polynomial.aeval ω RQ = 0 := by
      have hcomm : Polynomial.aeval ω RQ = Polynomial.aeval ω R := by
        simp only [RQ, Polynomial.aeval_def, Polynomial.eval₂_map]
        congr 1
      rw [hcomm, hR_root]
    have hΦQ_root : Polynomial.aeval ω ΦQ = 0 := by
      have hcomm : Polynomial.aeval ω ΦQ = Polynomial.aeval ω Φ := by
        rw [← hΦQ_eq, Polynomial.aeval_def, Polynomial.eval₂_map]
        congr 1
      rw [hcomm, hΦ_root]
    have hΦQ_irr : Irreducible ΦQ := Polynomial.cyclotomic.irreducible_rat hp.pos
    have hmin_dvd_ΦQ : minpoly ℚ ω ∣ ΦQ := minpoly.dvd ℚ ω hΦQ_root
    have hmin_dvd_RQ : minpoly ℚ ω ∣ RQ := minpoly.dvd ℚ ω hRQ_root
    have hmin_ne_unit : ¬ IsUnit (minpoly ℚ ω) := by
      have hint : IsIntegral ℚ ω := ⟨ΦQ, Polynomial.cyclotomic.monic p ℚ, hΦQ_root⟩
      exact (minpoly.irreducible hint).not_isUnit
    have hΦQ_dvd_min : ΦQ ∣ minpoly ℚ ω := by
      obtain ⟨u, hu⟩ := hmin_dvd_ΦQ
      rcases hΦQ_irr.isUnit_or_isUnit hu with h1 | h2
      · exact (hmin_ne_unit h1).elim
      · obtain ⟨v, rfl⟩ := h2
        refine ⟨(v⁻¹ : (Polynomial ℚ)ˣ), ?_⟩
        rw [hu, mul_assoc, Units.mul_inv, mul_one]
    have hΦQ_dvd_RQ : ΦQ ∣ RQ := dvd_trans hΦQ_dvd_min hmin_dvd_RQ
    have hle : ΦQ.natDegree ≤ RQ.natDegree := Polynomial.natDegree_le_of_dvd hΦQ_dvd_RQ hRQ_ne
    have hdeg_RQ : RQ.natDegree = R.natDegree := Polynomial.natDegree_map_eq_of_injective hiQ R
    have hdeg_ΦQ : ΦQ.natDegree = Φ.natDegree := by
      rw [← hΦQ_eq, Polynomial.natDegree_map_eq_of_injective hiQ Φ]
    omega
  refine ⟨Q /ₘ Φ, ?_⟩
  calc Q = R + Φ * (Q /ₘ Φ) := hdiv.symm
    _ = Polynomial.cyclotomic p ℤ * (Q /ₘ Φ) := by rw [hR_zero, zero_add]

private lemma chebotarev_det_ne_zero {p : ℕ} (hp : p.Prime) {m : ℕ}
    (r c : Fin m → ℕ) (hr_mono : StrictMono r) (hc_mono : StrictMono c)
    (hr_lt : ∀ i, r i < p) (hc_lt : ∀ j, c j < p) :
    Matrix.det (Matrix.of fun i j : Fin m => (omegaD p) ^ (r i * c j)) ≠ 0 := by
  let E : Finset (Fin m × Fin m) := Finset.univ.filter fun q => q.1 < q.2
  let D : MvPolynomial (Fin m) ℤ :=
    Matrix.det (Matrix.of fun i j : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (c j))
  let V : MvPolynomial (Fin m) ℤ :=
    ∏ q ∈ E, (MvPolynomial.X q.2 - MvPolynomial.X q.1 : MvPolynomial (Fin m) ℤ)
  obtain ⟨S, hDS⟩ := mv_vandermonde_dvd_det c
  -- Step 1: p ∤ S(1, ..., 1) by substituting X i ↦ t ^ i
  let φ : MvPolynomial (Fin m) ℤ →+* Polynomial ℤ :=
    (MvPolynomial.aeval fun i : Fin m => (Polynomial.X : Polynomial ℤ) ^ (i : ℕ)).toRingHom
  have hφD : φ D = ∏ q ∈ E, ((Polynomial.X : Polynomial ℤ) ^ (c q.2) - Polynomial.X ^ (c q.1)) := by
    change φ (Matrix.det _) = _
    rw [RingHom.map_det]
    have hmat : φ.mapMatrix (Matrix.of fun i j : Fin m =>
        (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (c j)) =
        (Matrix.vandermonde fun j : Fin m => (Polynomial.X : Polynomial ℤ) ^ (c j))ᵀ := by
      ext i j
      simp [φ, Matrix.vandermonde, ← pow_mul, mul_comm]
    rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
    symm
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp
  have hφV : φ V = ∏ q ∈ E, ((Polynomial.X : Polynomial ℤ) ^ (q.2 : ℕ) - Polynomial.X ^ (q.1 : ℕ)) := by
    simp only [V, map_prod, map_sub, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X]
  have hφD_fac : φ D = (Polynomial.X - 1 : Polynomial ℤ) ^ E.card *
      ∏ q ∈ E, ((Polynomial.X : Polynomial ℤ) ^ (c q.1) *
        ∑ t ∈ Finset.range (c q.2 - c q.1), Polynomial.X ^ t) := by
    rw [hφD]
    have hprod : ∏ q ∈ E, ((Polynomial.X : Polynomial ℤ) ^ (c q.2) - Polynomial.X ^ (c q.1)) =
        ∏ q ∈ E, ((Polynomial.X - 1 : Polynomial ℤ) *
          (Polynomial.X ^ (c q.1) * ∑ t ∈ Finset.range (c q.2 - c q.1), Polynomial.X ^ t)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      exact poly_X_pow_sub_X_pow (hc_mono (Finset.mem_filter.mp hq).2)
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]
  have hφV_fac : φ V = (Polynomial.X - 1 : Polynomial ℤ) ^ E.card *
      ∏ q ∈ E, ((Polynomial.X : Polynomial ℤ) ^ (q.1 : ℕ) *
        ∑ t ∈ Finset.range ((q.2 : ℕ) - (q.1 : ℕ)), Polynomial.X ^ t) := by
    rw [hφV]
    have hprod : ∏ q ∈ E, ((Polynomial.X : Polynomial ℤ) ^ (q.2 : ℕ) - Polynomial.X ^ (q.1 : ℕ)) =
        ∏ q ∈ E, ((Polynomial.X - 1 : Polynomial ℤ) *
          (Polynomial.X ^ (q.1 : ℕ) * ∑ t ∈ Finset.range ((q.2 : ℕ) - (q.1 : ℕ)), Polynomial.X ^ t)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      exact poly_X_pow_sub_X_pow (Fin.lt_def.mp (Finset.mem_filter.mp hq).2)
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]
  have hX1_ne : ((Polynomial.X - 1 : Polynomial ℤ) ^ E.card) ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hcancel :
      (∏ q ∈ E, ((Polynomial.X : Polynomial ℤ) ^ (c q.1) *
        ∑ t ∈ Finset.range (c q.2 - c q.1), Polynomial.X ^ t)) =
      (∏ q ∈ E, ((Polynomial.X : Polynomial ℤ) ^ (q.1 : ℕ) *
        ∑ t ∈ Finset.range ((q.2 : ℕ) - (q.1 : ℕ)), Polynomial.X ^ t)) * φ S := by
    apply mul_left_cancel₀ hX1_ne
    rw [← mul_assoc, ← hφV_fac, ← hφD_fac, ← map_mul, ← hDS]
  have heval1 := congrArg (Polynomial.eval 1) hcancel
  have hφS_eval1 : (φ S).eval 1 = MvPolynomial.eval (fun _ => (1 : ℤ)) S := by
    have heq : (Polynomial.evalRingHom (1 : ℤ)).comp φ =
        (MvPolynomial.eval (fun _ : Fin m => (1 : ℤ))) := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [φ]
      · intro i; simp [φ]
    exact RingHom.congr_fun heq S
  have hS1_eq : (∏ q ∈ E, ((c q.2 - c q.1 : ℕ) : ℤ)) =
      (∏ q ∈ E, (((q.2 : ℕ) - (q.1 : ℕ) : ℕ) : ℤ)) * MvPolynomial.eval (fun _ => (1 : ℤ)) S := by
    simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum, hφS_eval1] using heval1
  have hp_ndvd_S1 : ¬ ((p : ℤ) ∣ MvPolynomial.eval (fun _ => (1 : ℤ)) S) := by
    intro hdvd
    have hprod_dvd : (p : ℤ) ∣ (∏ q ∈ E, ((c q.2 - c q.1 : ℕ) : ℤ)) := by
      rw [hS1_eq]
      exact dvd_mul_of_dvd_right hdvd _
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rw [hp_prime_int.dvd_finsetProd_iff] at hprod_dvd
    obtain ⟨q, hq, hqdvd⟩ := hprod_dvd
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hdiff_pos : 0 < c q.2 - c q.1 := Nat.sub_pos_of_lt (hc_mono hq_lt)
    have hdiff_lt : c q.2 - c q.1 < p := lt_of_le_of_lt (Nat.sub_le _ _) (hc_lt q.2)
    have hnat_dvd : p ∣ (c q.2 - c q.1) := Int.natCast_dvd_natCast.mp hqdvd
    exact absurd (Nat.le_of_dvd hdiff_pos hnat_dvd) (not_le_of_gt hdiff_lt)
  -- Step 2: if det(ω^{r_i c_j}) = 0 then p ∣ S(1, ..., 1)
  intro hdet0
  let ψ : MvPolynomial (Fin m) ℤ →+* Polynomial ℤ :=
    (MvPolynomial.aeval fun i : Fin m => (Polynomial.X : Polynomial ℤ) ^ (r i)).toRingHom
  have hDS' : D = V * S := hDS
  have hψDS : ψ D = ψ V * ψ S := by rw [hDS', map_mul]
  have hω : IsPrimitiveRoot (omegaD p) p := isPrimitiveRoot_omegaD hp
  have hψD_eval : Polynomial.aeval (omegaD p) (ψ D) = 0 := by
    have hmat : ((Polynomial.aeval (omegaD p)).toRingHom.comp ψ).mapMatrix
        (Matrix.of fun i j : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (c j)) =
        Matrix.of fun i j : Fin m => (omegaD p) ^ (r i * c j) := by
      ext i j
      simp [ψ, ← pow_mul]
    change ((Polynomial.aeval (omegaD p)).toRingHom.comp ψ) (Matrix.det _) = 0
    rw [RingHom.map_det, hmat, hdet0]
  have hψV_ne : Polynomial.aeval (omegaD p) (ψ V) ≠ 0 := by
    simp only [V, map_prod, map_sub, ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X, map_pow, Polynomial.aeval_X]
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    intro hsub
    have heq : (omegaD p) ^ (r q.2) = (omegaD p) ^ (r q.1) := sub_eq_zero.mp hsub
    have hr2_mem : r q.2 ∈ (Finset.range p : Set ℕ) := by simp [hr_lt q.2]
    have hr1_mem : r q.1 ∈ (Finset.range p : Set ℕ) := by simp [hr_lt q.1]
    have hinj : r q.2 = r q.1 := hω.injOn_pow hr2_mem hr1_mem heq
    exact ne_of_gt (hr_mono hq_lt) hinj
  have hψS_eval : Polynomial.aeval (omegaD p) (ψ S) = 0 := by
    have hmul : Polynomial.aeval (omegaD p) (ψ V) * Polynomial.aeval (omegaD p) (ψ S) = 0 := by
      rw [← map_mul, ← hψDS, hψD_eval]
    rcases mul_eq_zero.mp hmul with h | h
    · exact (hψV_ne h).elim
    · exact h
  have hcyc_dvd : Polynomial.cyclotomic p ℤ ∣ ψ S :=
    cyclotomic_dvd_of_aeval_eq_zero hp hω (ψ S) hψS_eval
  obtain ⟨H, hH⟩ := hcyc_dvd
  have : Fact p.Prime := ⟨hp⟩
  have heval1' := congrArg (Polynomial.eval 1) hH
  rw [Polynomial.eval_mul, Polynomial.eval_one_cyclotomic_prime] at heval1'
  have hψS_eval1 : (ψ S).eval 1 = MvPolynomial.eval (fun _ => (1 : ℤ)) S := by
    have heq : (Polynomial.evalRingHom (1 : ℤ)).comp ψ =
        (MvPolynomial.eval (fun _ : Fin m => (1 : ℤ))) := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [ψ]
      · intro i; simp [ψ]
    exact RingHom.congr_fun heq S
  rw [hψS_eval1] at heval1'
  exact hp_ndvd_S1 ⟨H.eval 1, heval1'⟩

/-! ### Prime uncertainty principle from Chebotarev -/

private lemma uncertainty_prime {p : ℕ} (hp : p.Prime) (a : Fin p → ℂ) (ha : a ≠ 0) :
    p + 1 ≤ coherenceRankVec (∑ k : Fin p, a k • phiK p k) := by
  rw [coherenceRankVec_linear_comb]
  by_contra hlt
  push Not at hlt
  let A : Finset (Fin p) := Finset.univ.filter fun k => a k ≠ 0
  let B : Finset (Fin p) := Finset.univ.filter fun j =>
    ∑ k : Fin p, a k * (omegaD p) ^ ((j : ℕ) * (k : ℕ)) = 0
  let Bnz : Finset (Fin p) := Finset.univ.filter fun j =>
    ∑ k : Fin p, a k * (omegaD p) ^ ((j : ℕ) * (k : ℕ)) ≠ 0
  have hB_card : B.card + Bnz.card = p := by
    have hdisj : Disjoint B Bnz := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact h2 h1
    have hunion : B ∪ Bnz = Finset.univ := by
      ext j; simp [B, Bnz, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA_le_B : A.card ≤ B.card := by
    have : A.card + Bnz.card ≤ p := Nat.lt_succ_iff.mp hlt
    omega
  have hA_pos : 0 < A.card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply ha
    ext k
    by_contra hne
    have : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
    rw [h] at this
    exact Finset.notMem_empty k this
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hA_le_B
  let m := A.card
  let eA : Fin m ≃o A := A.orderIsoOfFin rfl
  let eB : Fin m ≃o B' := B'.orderIsoOfFin hB'card
  let r : Fin m → ℕ := fun i => ((eB i : Fin p) : ℕ)
  let c : Fin m → ℕ := fun j => ((eA j : Fin p) : ℕ)
  have hr_mono : StrictMono r := fun i₁ i₂ h => Fin.lt_def.mp (eB.strictMono h)
  have hc_mono : StrictMono c := fun j₁ j₂ h => Fin.lt_def.mp (eA.strictMono h)
  have hr_lt : ∀ i, r i < p := fun i => (eB i : Fin p).2
  have hc_lt : ∀ j, c j < p := fun j => (eA j : Fin p).2
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => (omegaD p) ^ (r i * c j)
  let x : Fin m → ℂ := fun j => a (eA j : Fin p)
  have hx_ne : x ≠ 0 := by
    intro h0
    let j0 : Fin m := ⟨0, hA_pos⟩
    have hxj0 : x j0 = 0 := congrFun h0 j0
    have hmem : (eA j0 : Fin p) ∈ A := (eA j0).2
    exact (Finset.mem_filter.mp hmem).2 hxj0
  have hMx : M *ᵥ x = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply, x]
    have hBi : (eB i : Fin p) ∈ B := hB'sub (eB i).2
    have hsum0 : ∑ k : Fin p, a k * (omegaD p) ^ (((eB i : Fin p) : ℕ) * (k : ℕ)) = 0 :=
      (Finset.mem_filter.mp hBi).2
    have hsumA : ∑ k ∈ A, a k * (omegaD p) ^ (((eB i : Fin p) : ℕ) * (k : ℕ)) = 0 := by
      rw [← hsum0]
      refine Finset.sum_subset (Finset.subset_univ A) fun k _ hk => ?_
      have hak : a k = 0 := by simpa [A] using hk
      simp [hak]
    have hbij : ∑ j : Fin m, (omegaD p) ^ (r i * c j) * a (eA j : Fin p) =
        ∑ k ∈ A, a k * (omegaD p) ^ (((eB i : Fin p) : ℕ) * (k : ℕ)) := by
      rw [← Finset.sum_coe_sort A]
      rw [← Equiv.sum_comp eA.toEquiv]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [RelIso.coe_fn_toEquiv, r, c]
      ring
    rw [hbij, hsumA]
  have hdet0 : M.det = 0 := by
    by_contra hdet_ne
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
    have h1 : x = M⁻¹ *ᵥ (M *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
    rw [hMx, Matrix.mulVec_zero] at h1
    exact hx_ne h1
  exact chebotarev_det_ne_zero hp r c hr_mono hc_mono hr_lt hc_lt hdet0

/-! ### Composite case -/

private lemma exists_low_rank_composite {d : ℕ} (hd : 1 ≤ d) (hnot : ¬ (d = 1 ∨ d.Prime)) :
    ∃ a : Fin d → ℂ, a ≠ 0 ∧ coherenceRankVec (∑ k : Fin d, a k • phiK d k) ≤ d := by
  have hd2 : 2 ≤ d := by
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · exact (hnot (Or.inl rfl)).elim
    · exact hlt
  have hnot_prime : ¬ d.Prime := fun hp => hnot (Or.inr hp)
  let r := d.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_ge2 : 2 ≤ r := hr_prime.two_le
  have hr_dvd : r ∣ d := Nat.minFac_dvd d
  have hr_lt : r < d := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hr_dvd) with h | h
    · exact h
    · exact (hnot_prime (h ▸ hr_prime)).elim
  let s := d / r
  have hrs : r * s = d := Nat.mul_div_cancel' hr_dvd
  have hs_ge2 : 2 ≤ s := by
    by_contra hs_lt
    have hs_le1 : s ≤ 1 := by omega
    have : d ≤ r := by nlinarith
    omega
  let a : Fin d → ℂ := fun k => if r ∣ (k : ℕ) then 1 else 0
  have ha_ne : a ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, by omega⟩
    simp [a] at h
  refine ⟨a, ha_ne, ?_⟩
  rw [coherenceRankVec_linear_comb]
  -- Bound |supp(a)| ≤ s
  have hsupp_a : (Finset.univ.filter fun i : Fin d => a i ≠ 0).card ≤ s := by
    let f : Fin d → Fin s := fun i => ⟨(i : ℕ) / r, by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r)]
      calc (i : ℕ) < d := i.2
        _ = s * r := by rw [← hrs, mul_comm]⟩
    have hinj : Set.InjOn f ↑(Finset.univ.filter fun i : Fin d => a i ≠ 0) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : r ∣ (i₁ : ℕ) := by
        have := (Finset.mem_filter.mp hi₁).2
        by_contra hnd; simp [a, hnd] at this
      have h2 : r ∣ (i₂ : ℕ) := by
        have := (Finset.mem_filter.mp hi₂).2
        by_contra hnd; simp [a, hnd] at this
      have hdiv : (i₁ : ℕ) / r = (i₂ : ℕ) / r := congrArg Fin.val heq
      ext
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
    calc (Finset.univ.filter fun i : Fin d => a i ≠ 0).card
        ≤ (Finset.univ : Finset (Fin s)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      _ = s := by simp
  -- Bound |supp(â)| ≤ r
  have hhat_zero : ∀ j : Fin d, ¬ (s ∣ (j : ℕ)) →
      ∑ k : Fin d, a k * (omegaD d) ^ ((j : ℕ) * (k : ℕ)) = 0 := by
    intro j hj_ndvd
    let g : Fin s → Fin d := fun t => ⟨t.1 * r, by
      calc t.1 * r < s * r := Nat.mul_lt_mul_of_pos_right t.2 (by omega)
        _ = d := by rw [mul_comm, hrs]⟩
    have hsum_eq : ∑ k : Fin d, a k * (omegaD d) ^ ((j : ℕ) * (k : ℕ)) =
        ∑ t : Fin s, ((omegaD d) ^ ((j : ℕ) * r)) ^ (t : ℕ) := by
      have hfilter : ∑ k : Fin d, a k * (omegaD d) ^ ((j : ℕ) * (k : ℕ)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => r ∣ (k : ℕ)),
            (omegaD d) ^ ((j : ℕ) * (k : ℕ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : r ∣ (k : ℕ) <;> simp [a, hk]
      rw [hfilter]
      symm
      refine Finset.sum_nbij g ?_ ?_ ?_ ?_
      · intro t _
        simp [g]
      · intro t₁ _ t₂ _ heq
        have hval : t₁.1 * r = t₂.1 * r := congrArg Fin.val heq
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hval)
      · intro k hk
        have hkdvd : r ∣ (k : ℕ) := (Finset.mem_filter.mp hk).2
        have hlt : (k : ℕ) / r < s := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r)]
          calc (k : ℕ) < d := k.2
            _ = s * r := by rw [← hrs, mul_comm]
        refine ⟨⟨(k : ℕ) / r, hlt⟩, Finset.mem_univ _, ?_⟩
        ext
        simp only [g]
        rw [mul_comm, Nat.mul_div_cancel' hkdvd]
      · intro t _
        simp only [g, ← pow_mul]
        congr 1; ring
    rw [hsum_eq]
    let ζ : ℂ := (omegaD d) ^ ((j : ℕ) * r)
    have hζ_pow : ζ ^ s = 1 := by
      simp only [ζ, ← pow_mul]
      rw [show (j : ℕ) * r * s = d * (j : ℕ) by rw [mul_assoc, hrs, mul_comm], pow_mul,
        omegaD_pow_d d hd, one_pow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      simp only [ζ, omegaD, ← Complex.exp_nat_mul] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrew : (((j : ℕ) * r : ℕ) : ℂ) * (-(2 * Real.pi * Complex.I) / (d : ℂ)) =
          (-(((j : ℕ) * r : ℕ) : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      rw [hrew] at hn
      have h2 : -(((j : ℕ) * r : ℕ) : ℂ) / (d : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hn
      have h3 : -(((j : ℕ) * r : ℕ) : ℂ) = (n : ℂ) * (d : ℂ) := (div_eq_iff hd').mp h2
      have h4 : -((j : ℕ) * r : ℤ) = n * (d : ℤ) := by exact_mod_cast h3
      have hd_dvd : (d : ℤ) ∣ ((j : ℕ) * r : ℤ) := ⟨-n, by linarith⟩
      have hd_dvd_nat : d ∣ (j : ℕ) * r := Int.natCast_dvd_natCast.mp hd_dvd
      have hrs_dvd : r * s ∣ (j : ℕ) * r := by
        obtain ⟨q, hq⟩ := hd_dvd_nat
        exact ⟨q, by rw [hrs, hq]⟩
      have hs_dvd : s ∣ (j : ℕ) := by
        rw [mul_comm r s] at hrs_dvd
        exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < r)).mp hrs_dvd
      exact hj_ndvd hs_dvd
    have hgeom : (ζ - 1) * ∑ t : Fin s, ζ ^ (t : ℕ) = 0 := by
      have hsum_range : ∑ t : Fin s, ζ ^ (t : ℕ) = ∑ t ∈ Finset.range s, ζ ^ t :=
        Fin.sum_univ_eq_sum_range (fun t => ζ ^ t) s
      rw [hsum_range, mul_comm, geom_sum_mul, hζ_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)
  have hsupp_hat : (Finset.univ.filter fun j : Fin d =>
      ∑ k : Fin d, a k * (omegaD d) ^ ((j : ℕ) * (k : ℕ)) ≠ 0).card ≤ r := by
    have hsub : (Finset.univ.filter fun j : Fin d =>
        ∑ k : Fin d, a k * (omegaD d) ^ ((j : ℕ) * (k : ℕ)) ≠ 0) ⊆
        Finset.univ.filter fun j : Fin d => s ∣ (j : ℕ) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hnd
      exact hj.2 (hhat_zero j hnd)
    let f : Fin d → Fin r := fun j => ⟨(j : ℕ) / s, by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < s)]
      calc (j : ℕ) < d := j.2
        _ = r * s := hrs.symm⟩
    have hinj : Set.InjOn f ↑(Finset.univ.filter fun j : Fin d => s ∣ (j : ℕ)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : s ∣ (j₁ : ℕ) := (Finset.mem_filter.mp hj₁).2
      have h2 : s ∣ (j₂ : ℕ) := (Finset.mem_filter.mp hj₂).2
      have hdiv : (j₁ : ℕ) / s = (j₂ : ℕ) / s := congrArg Fin.val heq
      ext
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
    calc (Finset.univ.filter fun j : Fin d =>
            ∑ k : Fin d, a k * (omegaD d) ^ ((j : ℕ) * (k : ℕ)) ≠ 0).card
        ≤ (Finset.univ.filter fun j : Fin d => s ∣ (j : ℕ)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin r)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      _ = r := by simp
  have hle : s + r ≤ d := by nlinarith
  omega

theorem solution (d : ℕ) (hd : 1 ≤ d) :
    ((d = 1 ∨ d.Prime) →
        ∀ a : Fin d → ℂ, a ≠ 0 → d + 1 ≤ coherenceRankVec (∑ k, a k • phiK d k)) ∧
      (¬ (d = 1 ∨ d.Prime) →
        ∃ a : Fin d → ℂ, a ≠ 0 ∧ coherenceRankVec (∑ k, a k • phiK d k) ≤ d) := by
  refine ⟨?_, exists_low_rank_composite hd⟩
  rintro (rfl | hp) a ha
  · rw [coherenceRankVec_linear_comb]
    have ha0 : a 0 ≠ 0 := by
      intro h0
      apply ha
      ext i
      fin_cases i
      exact h0
    have h1 : (Finset.univ.filter fun i : Fin 1 => a i ≠ 0) = Finset.univ := by
      ext i; fin_cases i; simp [ha0]
    have h2 : (Finset.univ.filter fun j : Fin 1 =>
        ∑ k : Fin 1, a k * (omegaD 1) ^ ((j : ℕ) * (k : ℕ)) ≠ 0) = Finset.univ := by
      ext j; fin_cases j; simp [ha0]
    rw [h1, h2]
    simp
  · exact uncertainty_prime hp a ha
