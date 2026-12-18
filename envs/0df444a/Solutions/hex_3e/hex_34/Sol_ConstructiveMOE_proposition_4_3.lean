-- Prove2me | solution 1 for ConstructiveMOE.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:19:37.006494+00:00
-- url     : https://prove2.me/submissions/837b900b-0294-44e1-8b7f-655b2bc54c89

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace ConstructiveMOE

noncomputable section

section GroupFacts

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] [Fintype Γ]

private lemma lamG_mul (g h : Γ) : lamG g * lamG h = lamG (g * h) := by
  ext x y
  simp only [lamG, mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (h * y)]
  · by_cases hx : x = g * (h * y)
    · simp [hx, mul_assoc]
    · simp [hx, ← mul_assoc]
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

private lemma lamG_one : lamG (1 : Γ) = 1 := by
  ext x y
  simp [lamG, one_apply]

private lemma lamG_apply (g x y : Γ) : lamG g x y = if x = g * y then 1 else 0 := rfl

private lemma lamG_conjTranspose (g : Γ) : (lamG g)ᴴ = lamG g⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, lamG_apply]
  by_cases h : y = g * x
  · rw [if_pos h, if_pos (by rw [h, inv_mul_cancel_left])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', mul_inv_cancel_left])), star_zero]

private lemma lamG_mem_unitary (g : Γ) : lamG g ∈ unitary (Matrix Γ Γ ℂ) := by
  rw [Unitary.mem_iff]
  constructor
  · show (lamG g)ᴴ * lamG g = 1
    rw [lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]
  · show lamG g * (lamG g)ᴴ = 1
    rw [lamG_conjTranspose, lamG_mul, mul_inv_cancel, lamG_one]

end GroupFacts

section TAfacts

variable (k m : ℕ) [NeZero k]

private lemma UU_norm_le (i j : Fin k) : ‖(Ugen k m i)ᴴ * Ugen k m j‖ ≤ 1 := by
  have h1 : (Ugen k m i)ᴴ * Ugen k m j ∈ unitary (Matrix (SLmod k m) (SLmod k m) ℂ) := by
    refine Submonoid.mul_mem _ ?_ (lamG_mem_unitary _)
    have := lamG_mem_unitary (aMod k m i)
    exact Unitary.star_mem this
  rw [CStarRing.norm_of_mem_unitary h1]

private lemma TA_sub (A B : Matrix (Fin k) (Fin k) ℂ) : TA k m (A - B) = TA k m A - TA k m B := by
  unfold TA
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [sub_smul]

private lemma TA_smul (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) : TA k m (c • A) = c • TA k m A := by
  unfold TA
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [smul_smul]

private lemma TA_add (A B : Matrix (Fin k) (Fin k) ℂ) : TA k m (A + B) = TA k m A + TA k m B := by
  have := TA_sub k m (A + B) B
  rw [add_sub_cancel_right] at this
  rw [this]; abel

private lemma TA_hermitian (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    (TA k m A).IsHermitian := by
  unfold TA IsHermitian
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    have := congrFun (congrFun hA i) j
    simp only [conjTranspose_apply] at this
    rw [← this]

private lemma TA_norm_le (A : Matrix (Fin k) (Fin k) ℂ) : ‖TA k m A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  unfold TA
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  split_ifs
  · simp
  · rw [norm_smul]
    calc ‖A i j‖ * ‖(Ugen k m i)ᴴ * Ugen k m j‖ ≤ ‖A i j‖ * 1 :=
          mul_le_mul_of_nonneg_left (UU_norm_le k m i j) (norm_nonneg _)
      _ = ‖A i j‖ := mul_one _

end TAfacts

section NetFacts

variable {k : ℕ} [NeZero k]

private lemma ER_hermitian (a b : Fin k) : (ER a b).IsHermitian := by
  unfold ER IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [add_comm]

private lemma EI_hermitian (a b : Fin k) : (EI a b).IsHermitian := by
  unfold EI IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [← neg_sub, smul_neg, ← neg_smul, neg_div, neg_neg]

private lemma Aq_hermitian (q : Pairs (Fin k) → ℤ × ℤ) : (Aq q).IsHermitian := by
  unfold Aq IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, (ER_hermitian _ _).eq,
    (EI_hermitian _ _).eq]
  simp [star_intCast]

private lemma Aq_diag (q : Pairs (Fin k) → ℤ × ℤ) (i : Fin k) : Aq q i i = 0 := by
  unfold Aq
  rw [Matrix.smul_apply]
  convert smul_zero _
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, ER, EI, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h1 : p.1.1 = i
  · have h2 : ¬ p.1.2 = i := fun h => hne (h1.trans h.symm)
    simp [h1, h2]
  · simp [h1]

end NetFacts

section DampFacts

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma X_hermitian (q : Pairs (Fin k) → ℤ × ℤ) :
    ((L : ℂ)⁻¹ • TA k m (Aq q)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, (TA_hermitian k m _ (Aq_hermitian q)).eq]
  simp [Complex.conj_ofReal]

private lemma pow_even_psd {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) (m : ℕ) : (X ^ (2 * m)).PosSemidef := by
  rw [pow_mul', sq]
  have h := posSemidef_conjTranspose_mul_self (X ^ m)
  rwa [conjTranspose_pow, hX.eq] at h

private lemma R_psd : (Rdamp k m η L).PosSemidef := by
  unfold Rdamp
  exact Matrix.posSemidef_sum _ (fun q _ => pow_even_psd _ (X_hermitian k m L q) m)

private lemma onePlusR_posDef : (1 + Rdamp k m η L).PosDef :=
  Matrix.PosDef.add_posSemidef Matrix.PosDef.one (R_psd k m η L)

private lemma F_posDef : (Fdamp k m η L).PosDef := (onePlusR_posDef k m η L).inv

private lemma F_herm : (Fdamp k m η L).IsHermitian := (F_posDef k m η L).isHermitian

private lemma F_mul : Fdamp k m η L * (1 + Rdamp k m η L) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (onePlusR_posDef k m η L).det_pos.ne')

private lemma mul_F : (1 + Rdamp k m η L) * Fdamp k m η L = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (onePlusR_posDef k m η L).det_pos.ne')

private lemma one_sub_F : 1 - Fdamp k m η L =
    Fdamp k m η L * (Rdamp k m η L + Rdamp k m η L * Rdamp k m η L) * Fdamp k m η L := by
  set F := Fdamp k m η L
  set R := Rdamp k m η L
  have h1 := F_mul k m η L
  have h2 := mul_F k m η L
  have e1 : F * (R + R * R) * F = F * R * ((1 + R) * F) := by noncomm_ring
  rw [e1, h2, mul_one]
  have e2 : 1 - F = F * (1 + R) - F := by rw [h1]
  rw [e2]; noncomm_ring

private lemma one_sub_F_psd : (1 - Fdamp k m η L).PosSemidef := by
  rw [one_sub_F]
  have hR := R_psd k m η L
  have hRR : (Rdamp k m η L * Rdamp k m η L).PosSemidef := by
    have : Rdamp k m η L * Rdamp k m η L = (Rdamp k m η L)ᴴ * Rdamp k m η L := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have := (hR.add hRR).conjTranspose_mul_mul_same (Fdamp k m η L)
  rwa [(F_herm k m η L).eq] at this

private lemma F_le_one : Fdamp k m η L ≤ 1 := by
  rw [Matrix.le_iff]; exact one_sub_F_psd k m η L

private lemma F_nonneg : 0 ≤ Fdamp k m η L := by
  rw [Matrix.nonneg_iff_posSemidef]; exact (F_posDef k m η L).posSemidef

end DampFacts

section CStar

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma real_ineq (t : ℝ) (m : ℕ) (hm : 1 ≤ m) : |t| ≤ 1 + t ^ (2 * m) := by
  have h2 : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
  by_cases ht : |t| ≤ 1
  · linarith
  · push_neg at ht
    have h3 : t ^ 2 ≤ t ^ (2 * m) := by
      rw [pow_mul]
      have : 1 ≤ t ^ 2 := by nlinarith [abs_mul_abs_self t, sq_abs t]
      exact le_self_pow₀ this (by omega)
    have h4 : |t| ≤ t ^ 2 := by
      rw [← sq_abs]; nlinarith
    linarith

private lemma self_le_one_add_pow (S : Matrix n n ℂ) (hS : IsSelfAdjoint S) (m : ℕ) (hm : 1 ≤ m) :
    S ≤ 1 + S ^ (2 * m) ∧ -S ≤ 1 + S ^ (2 * m) := by
  have e1 : cfc (fun t : ℝ => (1 + t ^ (2 * m)) - t) S = 1 + S ^ (2 * m) - S := by
    rw [cfc_sub (fun t : ℝ => 1 + t ^ (2 * m)) (fun t : ℝ => t) S,
      cfc_add S (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ (2 * m)), cfc_const_one ℝ S,
      cfc_pow (fun t : ℝ => t) (2 * m) S, cfc_id' ℝ S]
  have e2 : cfc (fun t : ℝ => (1 + t ^ (2 * m)) + t) S = 1 + S ^ (2 * m) + S := by
    rw [cfc_add S (fun t : ℝ => 1 + t ^ (2 * m)) (fun t : ℝ => t),
      cfc_add S (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ (2 * m)), cfc_const_one ℝ S,
      cfc_pow (fun t : ℝ => t) (2 * m) S, cfc_id' ℝ S]
  have h1 : 0 ≤ cfc (fun t : ℝ => (1 + t ^ (2 * m)) - t) S :=
    cfc_nonneg (fun t _ => by have := real_ineq t m hm; have := le_abs_self t; linarith)
  have h2 : 0 ≤ cfc (fun t : ℝ => (1 + t ^ (2 * m)) + t) S :=
    cfc_nonneg (fun t _ => by have := real_ineq t m hm; have := neg_abs_le t; linarith)
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · exact sub_nonneg.mp h1
  · rw [← sub_nonneg, sub_neg_eq_add]; exact h2

private lemma norm_le_of_bounds (X : Matrix n n ℂ) (hX : IsSelfAdjoint X) (c : ℝ)
    (h1 : X ≤ (c : ℂ) • 1) (h2 : -X ≤ (c : ℂ) • 1) : ‖X‖ ≤ c := by
  have e : ∀ r : ℝ, algebraMap ℝ (Matrix n n ℂ) r = (r : ℂ) • 1 := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    rw [← Complex.coe_smul]
  have h1' : X ≤ algebraMap ℝ (Matrix n n ℂ) c := by rw [e]; exact h1
  have h2' : algebraMap ℝ (Matrix n n ℂ) (-c) ≤ X := by
    rw [e]; push_cast
    rw [neg_smul]; exact neg_le.mp h2
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := X) hX with h | h
  · exact (le_algebraMap_iff_spectrum_le (ha := hX)).mp h1' _ h
  · have := (algebraMap_le_iff_le_spectrum (ha := hX)).mp h2' _ h
    linarith

end CStar

section FTF

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma FTF_norm_le (hL : 0 < L) (hm : 1 ≤ m) (q : Pairs (Fin k) → ℤ × ℤ)
    (hq : q ∈ qBox (Fin k) η) :
    ‖Fdamp k m η L * TA k m (Aq q) * Fdamp k m η L‖ ≤ L := by
  set F := Fdamp k m η L with hFdef
  set R := Rdamp k m η L with hRdef
  set S : Matrix (SLmod k m) (SLmod k m) ℂ := (L : ℂ)⁻¹ • TA k m (Aq q) with hSdef
  have hS : IsSelfAdjoint S := X_hermitian k m L q
  obtain ⟨hS1, hS2⟩ := self_le_one_add_pow S hS m hm
  have hSR : S ^ (2 * m) ≤ R := by
    rw [Matrix.le_iff, hRdef, Rdamp, ← Finset.add_sum_erase _ _ hq, add_sub_cancel_left]
    exact Matrix.posSemidef_sum _ (fun q' _ => pow_even_psd _ (X_hermitian k m L q') m)
  have hS1' : S ≤ 1 + R := hS1.trans (add_le_add le_rfl hSR)
  have hS2' : -S ≤ 1 + R := hS2.trans (add_le_add le_rfl hSR)
  have hFstar : star F = F := (F_herm k m η L).eq
  have hFRF : F * (1 + R) * F = F := by rw [hFdef, hRdef, F_mul, one_mul]
  have hc1 := star_left_conjugate_le_conjugate hS1' F
  have hc2 := star_left_conjugate_le_conjugate hS2' F
  rw [hFstar, hFRF] at hc1 hc2
  have hF1 := F_le_one k m η L
  have hX : IsSelfAdjoint (F * S * F) := by
    have := IsSelfAdjoint.conjugate hS F
    rw [hFstar] at this
    simpa [mul_assoc] using this
  have hb : ‖F * S * F‖ ≤ 1 := by
    apply norm_le_of_bounds _ hX 1
    · simpa using hc1.trans hF1
    · have : -(F * S * F) = F * -S * F := by noncomm_ring
      rw [this]; simpa using hc2.trans hF1
  have hT : TA k m (Aq q) = (L : ℂ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_smul]
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc L * ‖F * S * F‖ ≤ L * 1 := mul_le_mul_of_nonneg_left hb hL.le
    _ = L := mul_one L

end FTF

section Sup

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma hsNorm_smul (c : ℝ) (hc : 0 ≤ c) (B : Matrix (Fin k) (Fin k) ℂ) :
    hsNorm ((c : ℂ) • B) = c * hsNorm B := by
  unfold hsNorm
  have : ∀ i j, ‖((c : ℂ) • B) i j‖ ^ 2 = c ^ 2 * ‖B i j‖ ^ 2 := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  simp_rw [this, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma hsNorm_eq_zero (B : Matrix (Fin k) (Fin k) ℂ) (h : hsNorm B = 0) : B = 0 := by
  unfold hsNorm at h
  have h0 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 := by positivity
    rwa [Real.sqrt_eq_zero hnn] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h1 j (Finset.mem_univ _)
  simpa using h2

private lemma entry_le_hs (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) : ‖A i j‖ ≤ hsNorm A := by
  unfold hsNorm
  apply Real.le_sqrt_of_sq_le
  calc ‖A i j‖ ^ 2 ≤ ∑ j', ‖A i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)

private lemma F_norm_le_one : ‖Fdamp k m η L‖ ≤ 1 := by
  have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (F_nonneg k m η L) (F_le_one k m η L)
  rwa [norm_one] at this

private def Sset : Set ℝ :=
  {x | ∃ A : Matrix (Fin k) (Fin k) ℂ, InSF A ∧ x = ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖}

private lemma FTF_le_TA (A : Matrix (Fin k) (Fin k) ℂ) :
    ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖ ≤ ‖TA k m A‖ := by
  have hF := F_norm_le_one k m η L
  calc ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖
      ≤ ‖Fdamp k m η L‖ * ‖TA k m A‖ * ‖Fdamp k m η L‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖TA k m A‖ * 1 := by gcongr
    _ = ‖TA k m A‖ := by ring

private lemma Sset_bdd : BddAbove (Sset k m η L) := by
  refine ⟨(k : ℝ) ^ 2, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  refine (FTF_le_TA k m η L A).trans ((TA_norm_le k m A).trans ?_)
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1 : ℝ) := by
        gcongr with i _ j _
        exact (entry_le_hs k A i j).trans hA.2.1.le
    _ = (k : ℝ) ^ 2 := by simp; ring

private lemma Sset_nonneg : 0 ≤ sSup (Sset k m η L) :=
  Real.sSup_nonneg (fun x ⟨A, _, hx⟩ => hx ▸ norm_nonneg _)

private lemma FTF_HZ_le (B : Matrix (Fin k) (Fin k) ℂ) (hB : B.IsHermitian) (hd : ∀ i, B i i = 0) :
    ‖Fdamp k m η L * TA k m B * Fdamp k m η L‖ ≤ hsNorm B * sSup (Sset k m η L) := by
  by_cases h0 : hsNorm B = 0
  · have hB0 := hsNorm_eq_zero k B h0
    subst hB0
    have : TA k m (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
      have := TA_smul k m 0 (0 : Matrix (Fin k) (Fin k) ℂ)
      simpa using this
    rw [this, h0]; simp
  · have hc : 0 < hsNorm B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    set c := hsNorm B with hcdef
    set B' := ((c⁻¹ : ℝ) : ℂ) • B with hB'
    have hB'SF : InSF B' := by
      refine ⟨?_, ?_, ?_⟩
      · unfold IsHermitian
        rw [hB', conjTranspose_smul, hB.eq]
        simp [Complex.conj_ofReal]
      · rw [hB', hsNorm_smul k (c⁻¹) (inv_nonneg.mpr hc.le), ← hcdef, inv_mul_cancel₀ hc.ne']
      · intro i; rw [hB', Matrix.smul_apply, hd i, smul_zero]
    have hle : ‖Fdamp k m η L * TA k m B' * Fdamp k m η L‖ ≤ sSup (Sset k m η L) :=
      le_csSup (Sset_bdd k m η L) ⟨B', hB'SF, rfl⟩
    have hBB : B = ((c : ℝ) : ℂ) • B' := by
      rw [hB', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    rw [hBB, TA_smul, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hle hc.le

private lemma Sset_le (hL : 0 < L) (hm : 1 ≤ m) (ε : ℝ) (hε : ε < 1) (hnet : IsEpsNet (Fin k) η ε) :
    sSup (Sset k m η L) ≤ L / (1 - ε) := by
  have h1ε : 0 < 1 - ε := by linarith
  set s := sSup (Sset k m η L) with hs
  have hs0 := Sset_nonneg k m η L
  by_cases hε0 : ε < 0
  · -- no element of S_F can exist
    have hempty : Sset k m η L = ∅ := by
      ext x
      simp only [Sset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨A, hA, -⟩
      obtain ⟨q, _, hq⟩ := hnet A hA
      have := Real.sqrt_nonneg (∑ i, ∑ j, ‖(A - Aq q) i j‖ ^ 2)
      unfold hsNorm at hq
      linarith
    rw [hs, hempty, Real.sSup_empty]
    positivity
  push_neg at hε0
  have key : s ≤ L + ε * s := by
    apply Real.sSup_le _ (by positivity)
    rintro x ⟨A, hA, rfl⟩
    obtain ⟨q, hq, hdist⟩ := hnet A hA
    have hBh : (A - Aq q).IsHermitian := hA.1.sub (Aq_hermitian q)
    have hBd : ∀ i, (A - Aq q) i i = 0 := by
      intro i; rw [Matrix.sub_apply, hA.2.2 i, Aq_diag q i, sub_zero]
    have hsplit : TA k m A = TA k m (Aq q) + TA k m (A - Aq q) := by
      rw [TA_sub]; abel
    rw [hsplit, Matrix.mul_add, Matrix.add_mul]
    refine (norm_add_le _ _).trans ?_
    have h1 := FTF_norm_le k m η L hL hm q hq
    have h2 := FTF_HZ_le k m η L (A - Aq q) hBh hBd
    have h3 : hsNorm (A - Aq q) * s ≤ ε * s := mul_le_mul_of_nonneg_right hdist hs0
    linarith
  rw [le_div_iff₀ h1ε]
  linarith

end Sup

section Channel

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma Phi_apply (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (s t : Fin k) : Phi k m η L ρ s t =
    (k : ℂ)⁻¹ * (Ugen k m s * Fdamp k m η L * ρ * Fdamp k m η L * (Ugen k m t)ᴴ).trace +
      if s = t then (k : ℂ)⁻¹ * ((1 - Fdamp k m η L * Fdamp k m η L) * ρ).trace else 0 := by
  simp [Phi, dampedChannel, Fintype.card_fin]

private lemma U_left (s : Fin k) : (Ugen k m s)ᴴ * Ugen k m s = 1 := by
  unfold Ugen; rw [lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]

private lemma trace_UXU (s : Fin k) (X : Matrix (SLmod k m) (SLmod k m) ℂ) :
    (Ugen k m s * X * (Ugen k m s)ᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, U_left, one_mul]

private lemma Phi_diag (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.trace = 1) (s : Fin k) :
    Phi k m η L ρ s s = (k : ℂ)⁻¹ := by
  rw [Phi_apply, if_pos rfl]
  set F := Fdamp k m η L
  have h1 : (Ugen k m s * F * ρ * F * (Ugen k m s)ᴴ).trace = (F * F * ρ).trace := by
    rw [show Ugen k m s * F * ρ * F * (Ugen k m s)ᴴ = Ugen k m s * (F * ρ * F) * (Ugen k m s)ᴴ by
      simp only [mul_assoc], trace_UXU, Matrix.trace_mul_cycle]
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ]
  ring

private lemma one_sub_FF : 1 - Fdamp k m η L * Fdamp k m η L =
    Fdamp k m η L * (2 • Rdamp k m η L + Rdamp k m η L * Rdamp k m η L) * Fdamp k m η L := by
  set F := Fdamp k m η L
  set R := Rdamp k m η L
  have h1 := F_mul k m η L
  have h2 := mul_F k m η L
  have e : F * (2 • R + R * R) * F = F * (1 + R) * ((1 + R) * F) - F * F := by
    simp only [two_nsmul]; noncomm_ring
  rw [e, h1, h2, one_mul]

private lemma one_sub_FF_psd : (1 - Fdamp k m η L * Fdamp k m η L).PosSemidef := by
  rw [one_sub_FF]
  have hR := R_psd k m η L
  have hRR : (Rdamp k m η L * Rdamp k m η L).PosSemidef := by
    have : Rdamp k m η L * Rdamp k m η L = (Rdamp k m η L)ᴴ * Rdamp k m η L := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have h2R : (2 • Rdamp k m η L).PosSemidef := by
    rw [two_nsmul]; exact hR.add hR
  have := (h2R.add hRR).conjTranspose_mul_mul_same (Fdamp k m η L)
  rwa [(F_herm k m η L).eq] at this

private lemma psd_factor (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef) :
    ∃ B : Matrix (SLmod k m) (SLmod k m) ℂ, ρ = Bᴴ * B := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

private lemma trace_psd_mul_nonneg (ρ Y : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (hY : Y.PosSemidef) : 0 ≤ (ρ * Y).trace.re := by
  obtain ⟨B, rfl⟩ := psd_factor k m ρ hρ
  have h : (Bᴴ * B * Y).trace = (B * Y * Bᴴ).trace := by
    rw [Matrix.trace_mul_cycle B Y Bᴴ]
  rw [h]
  have hp : (B * Y * Bᴴ).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same Bᴴ
    rwa [conjTranspose_conjTranspose] at this
  have := hp.trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

private lemma Phi_psd (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef) :
    (Phi k m η L ρ).PosSemidef := by
  set F := Fdamp k m η L with hF
  obtain ⟨B, hB⟩ := psd_factor k m ρ hρ
  set W : Fin k → Matrix (SLmod k m) (SLmod k m) ℂ := fun s => Ugen k m s * F * Bᴴ with hW
  set M : Matrix (SLmod k m × SLmod k m) (Fin k) ℂ := fun z s => W s z.1 z.2 with hM
  set c : ℂ := (k : ℂ)⁻¹ * ((1 - F * F) * ρ).trace with hc
  have hFh : Fᴴ = F := (F_herm k m η L).eq
  have hΛ : ∀ s t, (Ugen k m s * F * ρ * F * (Ugen k m t)ᴴ).trace = (Mᴴ * M) t s := by
    intro s t
    rw [hB]
    have e1 : (Ugen k m s * F * (Bᴴ * B) * F * (Ugen k m t)ᴴ).trace = ((W t)ᴴ * W s).trace := by
      rw [hW]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hFh]
      rw [show Ugen k m s * F * (Bᴴ * B) * F * (Ugen k m t)ᴴ =
        (Ugen k m s * F * Bᴴ) * (B * F * (Ugen k m t)ᴴ) by simp only [mul_assoc],
        Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [e1, Matrix.trace, mul_apply]
    simp only [diag_apply, mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdecomp : Phi k m η L ρ = (k : ℂ)⁻¹ • (Mᴴ * M)ᵀ + c • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext s t
    rw [Phi_apply, hΛ s t]
    simp only [Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, one_apply, hc]
    split_ifs <;> ring
  rw [hdecomp]
  have hk0 : (0 : ℂ) ≤ (k : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  have hc0 : (0 : ℂ) ≤ c := by
    rw [hc]
    have ht := trace_psd_mul_nonneg k m ρ (1 - F * F) hρ (one_sub_FF_psd k m η L)
    rw [Matrix.trace_mul_comm] at ht
    have him : ((1 - F * F) * ρ).trace.im = 0 := by
      have hH : ((1 - F * F) * ρ).trace = star ((1 - F * F) * ρ).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ.1.eq, (one_sub_FF_psd k m η L).1.eq,
          Matrix.trace_mul_comm]
      have := congrArg Complex.im hH
      simp at this
      linarith
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    apply mul_nonneg (Complex.zero_le_real.mpr (by positivity))
    rw [Complex.nonneg_iff]
    exact ⟨ht, him.symm⟩
  exact ((posSemidef_conjTranspose_mul_self M).transpose.smul hk0).add (PosSemidef.one.smul hc0)

private lemma trace_le_norm (ρ X : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hX : IsSelfAdjoint X) : (ρ * X).trace.re ≤ ‖X‖ := by
  have h1 : X ≤ algebraMap ℝ (Matrix (SLmod k m) (SLmod k m) ℂ) ‖X‖ := hX.le_algebraMap_norm_self
  rw [Matrix.le_iff] at h1
  have h2 := trace_psd_mul_nonneg k m ρ _ hρ h1
  rw [Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, htr] at h2
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] at h2
  linarith

private lemma key_identity (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (ρ * (Fdamp k m η L * TA k m (Phi k m η L ρ - (k : ℂ)⁻¹ • 1) * Fdamp k m η L)).trace =
      (k : ℂ) * ∑ a, ∑ b, (((‖(Phi k m η L ρ - (k : ℂ)⁻¹ • 1) a b‖ ^ 2 : ℝ)) : ℂ) := by
  set σ := Phi k m η L ρ with hσdef
  set D : Matrix (Fin k) (Fin k) ℂ := σ - (k : ℂ)⁻¹ • 1 with hDdef
  set F := Fdamp k m η L with hF
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hσH : σ.IsHermitian := (Phi_psd k m η L ρ hρ).1
  have hDH : ∀ a b, D b a = star (D a b) := by
    intro a b
    have := congrFun (congrFun hσH b) a
    simp only [conjTranspose_apply] at this
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    rw [← this]
    by_cases h : a = b
    · subst h; simp [Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hDoff : ∀ a b, a ≠ b → (Ugen k m a * F * ρ * F * (Ugen k m b)ᴴ).trace = (k : ℂ) * D a b := by
    intro a b hab
    have hσab : σ a b = (k : ℂ)⁻¹ * (Ugen k m a * F * ρ * F * (Ugen k m b)ᴴ).trace := by
      rw [hσdef, Phi_apply, if_neg hab, add_zero]
    have hDab : D a b = σ a b := by simp [hDdef, hab]
    rw [hDab, hσab]
    field_simp
  have hDdiag : ∀ a, D a a = 0 := by
    intro a
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, if_true, smul_eq_mul, mul_one,
      hσdef, Phi_diag k m η L ρ htr a, sub_self]
  unfold TA
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, hDdiag]
    simp
  · rw [if_neg hab, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have e : (ρ * (F * ((Ugen k m a)ᴴ * Ugen k m b) * F)).trace =
        (Ugen k m b * F * ρ * F * (Ugen k m a)ᴴ).trace := by
      rw [Matrix.trace_mul_comm ρ, Matrix.trace_mul_comm (Ugen k m b * F * ρ * F) (Ugen k m a)ᴴ]
      rw [show (Ugen k m a)ᴴ * (Ugen k m b * F * ρ * F) = ((Ugen k m a)ᴴ * Ugen k m b * F * ρ) * F by
        simp only [mul_assoc], Matrix.trace_mul_comm _ F]
      simp only [mul_assoc]
    rw [e, hDoff b a (Ne.symm hab), hDH a b]
    rw [show (((‖D a b‖ ^ 2 : ℝ)) : ℂ) = D a b * star (D a b) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; try push_cast; try ring]
    ring

end Channel

section Real

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma lamG_transpose {Γ : Type*} [Group Γ] [DecidableEq Γ] [Fintype Γ] (g : Γ) :
    (lamG g)ᵀ = (lamG g)ᴴ := by
  ext x y
  simp only [transpose_apply, conjTranspose_apply, lamG_apply]
  split_ifs <;> simp

private lemma ER_transpose (a b : Fin k) : (ER a b)ᵀ = ER a b := by
  unfold ER
  rw [transpose_smul, transpose_add, transpose_single, transpose_single, add_comm]

private lemma EI_transpose (a b : Fin k) : (EI a b)ᵀ = -EI a b := by
  unfold EI
  rw [transpose_smul, transpose_sub, transpose_single, transpose_single, ← smul_neg, neg_sub]

private def flipq (q : Pairs (Fin k) → ℤ × ℤ) : Pairs (Fin k) → ℤ × ℤ := fun p => ((q p).1, -(q p).2)

private lemma flipq_flipq (q : Pairs (Fin k) → ℤ × ℤ) : flipq k (flipq k q) = q := by
  funext p; simp [flipq]

private lemma flipq_mem (q : Pairs (Fin k) → ℤ × ℤ) (hq : q ∈ qBox (Fin k) η) :
    flipq k q ∈ qBox (Fin k) η := by
  unfold qBox at hq ⊢
  rw [Finset.mem_erase] at hq ⊢
  obtain ⟨hne, hmem⟩ := hq
  refine ⟨?_, ?_⟩
  · intro h
    apply hne
    rw [← flipq_flipq k q, h]
    funext p; simp [flipq]
  · rw [Fintype.mem_piFinset] at hmem ⊢
    intro p
    have := hmem p
    simp only [Finset.mem_product, Finset.mem_Icc] at this ⊢
    simp only [flipq]
    omega

private lemma Aq_transpose (q : Pairs (Fin k) → ℤ × ℤ) : (Aq q)ᵀ = Aq (flipq k q) := by
  unfold Aq
  rw [transpose_smul, transpose_sum]
  congr 1
  · simp [flipq]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [transpose_add, transpose_smul, transpose_smul, ER_transpose, EI_transpose]
    simp [flipq]

private lemma TA_transpose (A : Matrix (Fin k) (Fin k) ℂ) : (TA k m A)ᵀ = TA k m Aᵀ := by
  unfold TA
  rw [transpose_sum]
  simp_rw [transpose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), transpose_smul, transpose_mul, transpose_apply]
    congr 1
    unfold Ugen
    simp only [lamG_transpose, lamG_conjTranspose, inv_inv]

private lemma R_transpose : (Rdamp k m η L)ᵀ = Rdamp k m η L := by
  unfold Rdamp
  rw [transpose_sum]
  simp_rw [transpose_pow, transpose_smul, TA_transpose, Aq_transpose]
  exact Finset.sum_nbij' (flipq k) (flipq k) (fun q hq => flipq_mem k η q hq)
    (fun q hq => flipq_mem k η q hq) (fun q _ => flipq_flipq k q) (fun q _ => flipq_flipq k q)
    (fun q _ => rfl)

private lemma F_transpose : (Fdamp k m η L)ᵀ = Fdamp k m η L := by
  unfold Fdamp
  rw [transpose_nonsing_inv, transpose_add, transpose_one, R_transpose]

end Real

section Kraus

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma trace_mul_single' {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (a b : n) : (A * Matrix.single a b 1 * B).trace = (B * A) b a := by
  rw [Matrix.trace_mul_cycle]
  set Cm := B * A with hC
  rw [Matrix.trace]
  simp only [diag_apply]
  have h1 : ∀ x, (Cm * (Matrix.single a b (1 : ℂ) : Matrix n n ℂ)) x x =
      if b = x then Cm x a else 0 := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · by_cases hb : b = x <;> simp [Matrix.single_apply, hb]
    · intro y _ hy; simp [Matrix.single_apply, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_ite_eq]
  simp

private lemma exists_G : ∃ G : Matrix (SLmod k m) (SLmod k m) ℂ,
    1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G := by
  have h0 : 0 ≤ 1 - Fdamp k m η L * Fdamp k m η L :=
    Matrix.nonneg_iff_posSemidef.mpr (one_sub_FF_psd k m η L)
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

/-- Kraus operators of `Φ`. -/
private def Kr (G : Matrix (SLmod k m) (SLmod k m) ℂ) :
    SLmod k m ⊕ (SLmod k m × Fin k) → Matrix (Fin k) (SLmod k m) ℂ
  | Sum.inl y => fun i a => (((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * Fdamp k m η L) y a
  | Sum.inr (y, i0) => fun i a => if i = i0 then (((Real.sqrt k : ℝ) : ℂ))⁻¹ * G y a else 0

private lemma sqrtk_sq : (((Real.sqrt k : ℝ) : ℂ))⁻¹ * star ((((Real.sqrt k : ℝ) : ℂ))⁻¹) = (k : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

private lemma Phi_single_kraus (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (hG : 1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G) (a b : SLmod k m) (i j : Fin k) :
    Phi k m η L (Matrix.single a b 1) i j =
      ∑ x, Kr k m η L G x i a * star (Kr k m η L G x j b) := by
  set F := Fdamp k m η L with hF
  have hFh : Fᴴ = F := (F_herm k m η L).eq
  rw [Phi_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Kr]
  -- first term
  have e1 : (Ugen k m i * F * Matrix.single a b 1 * F * (Ugen k m j)ᴴ).trace =
      ∑ y, (Ugen k m i * F) y a * star ((Ugen k m j * F) y b) := by
    rw [show Ugen k m i * F * Matrix.single a b 1 * F * (Ugen k m j)ᴴ =
      (Ugen k m i * F) * Matrix.single a b 1 * (F * (Ugen k m j)ᴴ) by simp only [mul_assoc],
      trace_mul_single', mul_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [mul_comm]
    congr 1
    have : F * (Ugen k m j)ᴴ = (Ugen k m j * F)ᴴ := by rw [conjTranspose_mul, hFh]
    rw [this, conjTranspose_apply]
  have e2 : ((1 - F * F) * Matrix.single a b 1).trace = ∑ y, G y a * star (G y b) := by
    rw [show (1 - F * F) * Matrix.single a b 1 = (1 - F * F) * Matrix.single a b 1 * 1 by rw [mul_one],
      trace_mul_single', one_mul, hG, mul_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [conjTranspose_apply, mul_comm]
  rw [e1, e2]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [star_mul', ← sqrtk_sq k]
    ring
  · by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_eq_single i]
      · simp only [if_true, star_mul']
        rw [← sqrtk_sq k]; ring
      · intro i0 _ hi0; simp [Ne.symm hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hij]
      symm
      refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun i0 _ => ?_))
      by_cases h1 : i = i0
      · subst h1; simp [hij, Ne.symm hij]
      · simp [h1]

private lemma bell_pure_apply {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (a c b e : n) :
    pureState (bellVec n) (a, c) (b, e) = if a = c ∧ b = e then ((Fintype.card n : ℂ))⁻¹ else 0 := by
  unfold pureState bellVec
  rw [vecMulVec_apply, Pi.star_apply]
  set Dr : ℝ := (Fintype.card n : ℝ) with hDr
  have hD : (0 : ℝ) < Dr := by rw [hDr]; exact_mod_cast Fintype.card_pos
  dsimp only
  by_cases h1 : a = c
  · by_cases h2 : b = e
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, star_inv₀, Complex.star_def, Complex.conj_ofReal,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hD.le, hDr]
      push_cast; rfl
    · rw [if_pos h1, if_neg h2, if_neg (show ¬(a = c ∧ b = e) from fun h => h2 h.2)]; simp
  · rw [if_neg h1, if_neg (show ¬(a = c ∧ b = e) from fun h => h1 h.1)]; simp

private def vK (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (p : (SLmod k m ⊕ (SLmod k m × Fin k)) × (SLmod k m ⊕ (SLmod k m × Fin k)))
    (z : Fin k × Fin k) : ℂ :=
  (((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ *
    ∑ a, Kr k m η L G p.1 z.1 a * Kr k m η L G p.2 z.2 a

private lemma sigma_entry (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (hG : 1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G) (z w : Fin k × Fin k) :
    tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) z w =
      ∑ p, vK k m η L G p z * star (vK k m η L G p w) := by
  set D : ℂ := (Fintype.card (SLmod k m) : ℂ) with hD
  have hsq : (((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ *
      star ((((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹) = D⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  unfold tensorMap
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, bell_pure_apply]
  rw [← hD]
  have step : ∀ a b : SLmod k m, ∑ c, ∑ e, (if a = c ∧ b = e then D⁻¹ else 0) *
      (Phi k m η L (Matrix.single a b 1) z.1 w.1 * Phi k m η L (Matrix.single c e 1) z.2 w.2) =
      D⁻¹ * (Phi k m η L (Matrix.single a b 1) z.1 w.1 * Phi k m η L (Matrix.single a b 1) z.2 w.2) := by
    intro a b
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; refine Finset.sum_eq_zero (fun e _ => ?_); simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [step, Phi_single_kraus k m η L G hG]
  -- RHS
  simp only [vK, star_mul', star_sum]
  rw [Fintype.sum_prod_type]
  have hR : ∀ x x' : SLmod k m ⊕ (SLmod k m × Fin k),
      (((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ * (∑ a, Kr k m η L G x z.1 a * Kr k m η L G x' z.2 a) *
        (star ((((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹) *
          ∑ b, star (Kr k m η L G x w.1 b) * star (Kr k m η L G x' w.2 b)) =
      ∑ a, ∑ b, D⁻¹ * (Kr k m η L G x z.1 a * star (Kr k m η L G x w.1 b) * (Kr k m η L G x' z.2 a * star (Kr k m η L G x' w.2 b))) := by
    intro x x'
    rw [show ∀ (c1 c2 S1 S2 : ℂ), c1 * S1 * (c2 * S2) = (c1 * c2) * (S1 * S2) by intros; ring, hsq,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  simp_rw [hR]
  -- LHS: Σ_a Σ_b D⁻¹ * ((Σ_x ..) * (Σ_x' ..))
  have hL : ∀ a b : SLmod k m, D⁻¹ * ((∑ x, Kr k m η L G x z.1 a * star (Kr k m η L G x w.1 b)) *
      (∑ x', Kr k m η L G x' z.2 a * star (Kr k m η L G x' w.2 b))) =
      ∑ x, ∑ x', D⁻¹ * (Kr k m η L G x z.1 a * star (Kr k m η L G x w.1 b) * (Kr k m η L G x' z.2 a * star (Kr k m η L G x' w.2 b))) := by
    intro a b
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
  simp_rw [hL]
  -- now reorder Σ_a Σ_b Σ_x Σ_x' = Σ_x Σ_x' Σ_a Σ_b
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]

private def Gm (G : Matrix (SLmod k m) (SLmod k m) ℂ) :
    Matrix ((SLmod k m ⊕ (SLmod k m × Fin k)) × (SLmod k m ⊕ (SLmod k m × Fin k))) (Fin k × Fin k) ℂ :=
  fun p w => star (vK k m η L G p w)

private lemma sigma_eq (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (hG : 1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G) :
    tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) =
      (Gm k m η L G)ᴴ * Gm k m η L G := by
  ext z w
  rw [sigma_entry k m η L G hG, mul_apply]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [conjTranspose_apply]
  show _ = star (star (vK k m η L G p z)) * star (vK k m η L G p w)
  rw [star_star]

private lemma sigma_psd :
    (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m)))).PosSemidef := by
  obtain ⟨G, hG⟩ := exists_G k m η L
  rw [sigma_eq k m η L G hG]
  exact posSemidef_conjTranspose_mul_self _

private lemma trace_Phi_single (a b : SLmod k m) :
    (Phi k m η L (Matrix.single a b 1)).trace = if a = b then 1 else 0 := by
  set F := Fdamp k m η L with hF
  rw [Matrix.trace]
  simp only [diag_apply, Phi_apply, if_true]
  simp only [← hF]
  have h1 : ∀ i : Fin k, (Ugen k m i * F * Matrix.single a b 1 * F * (Ugen k m i)ᴴ).trace =
      (F * F * Matrix.single a b 1).trace := by
    intro i
    rw [show Ugen k m i * F * Matrix.single a b 1 * F * (Ugen k m i)ᴴ =
      Ugen k m i * (F * Matrix.single a b 1 * F) * (Ugen k m i)ᴴ by simp only [mul_assoc],
      trace_UXU, Matrix.trace_mul_cycle]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [nsmul_eq_mul, nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ hk0, mul_inv_cancel_left₀ hk0, add_sub_cancel]
  rw [Matrix.trace]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single a]
    · simp
    · intro y _ hy; simp [Matrix.single_apply, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    simp only [diag_apply, Matrix.single_apply]
    by_cases hy : a = y
    · subst hy; simp [h, Ne.symm h]
    · simp [hy]

private lemma sigma_trace :
    (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m)))).trace = 1 := by
  unfold tensorMap
  simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, trace_Phi_single,
    bell_pure_apply, smul_eq_mul]
  set D : ℂ := (Fintype.card (SLmod k m) : ℂ) with hDdef
  have hD : D ≠ 0 := by rw [hDdef]; exact_mod_cast Fintype.card_ne_zero
  have step : ∀ a b : SLmod k m, ∑ c, ∑ e, (if a = c ∧ b = e then D⁻¹ else 0) *
      ((if a = b then (1 : ℂ) else 0) * (if c = e then 1 else 0)) = if a = b then D⁻¹ else 0 := by
    intro a b
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · by_cases h : a = b <;> simp [h]
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; refine Finset.sum_eq_zero (fun e _ => ?_); simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [step]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [hDdef]
  field_simp

private lemma overlap_eq (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (hG : 1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G) :
    (star (bellVec (Fin k)) ⬝ᵥ
      (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) *ᵥ bellVec (Fin k))).re =
      ∑ p, ‖(Gm k m η L G *ᵥ bellVec (Fin k)) p‖ ^ 2 := by
  rw [sigma_eq k m η L G hG, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma Gm_bell_inl (G : Matrix (SLmod k m) (SLmod k m) ℂ) (y y' : SLmod k m) :
    (Gm k m η L G *ᵥ bellVec (Fin k)) (Sum.inl y, Sum.inl y') =
      ((((Real.sqrt k)⁻¹ * (Real.sqrt (Fintype.card (SLmod k m)))⁻¹ * (k : ℝ)⁻¹ : ℝ)) : ℂ) *
        star ((∑ i, Ugen k m i * Fdamp k m η L * Fdamp k m η L * (Ugen k m i)ᴴ) y y') := by
  set F := Fdamp k m η L with hF
  have hFt : Fᵀ = F := F_transpose k m η L
  simp only [mulVec, dotProduct, Gm, vK, bellVec, Kr]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin k, ∑ j : Fin k, star ((((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ *
      ∑ a, (((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y a *
        ((((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m j * F) y' a)) *
      (if i = j then (((Real.sqrt (Fintype.card (Fin k)) : ℝ) : ℂ))⁻¹ else 0) =
      star ((((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ *
      ∑ a, (((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y a *
        ((((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y' a)) *
      (((Real.sqrt (Fintype.card (Fin k)) : ℝ) : ℂ))⁻¹ := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [] at hinner ⊢
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  rw [Matrix.sum_apply, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hprod : ∑ a, (Ugen k m i * F) y a * (Ugen k m i * F) y' a =
      (Ugen k m i * F * F * (Ugen k m i)ᴴ) y y' := by
    have : Ugen k m i * F * F * (Ugen k m i)ᴴ = (Ugen k m i * F) * (Ugen k m i * F)ᵀ := by
      rw [transpose_mul, hFt]
      unfold Ugen
      rw [lamG_transpose]
      simp only [mul_assoc]
    rw [this, mul_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [transpose_apply]
  have e : ∑ a, (((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y a *
      ((((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y' a) =
      ((((Real.sqrt k : ℝ) : ℂ))⁻¹ * (((Real.sqrt k : ℝ) : ℂ))⁻¹) *
        ∑ a, (Ugen k m i * F) y a * (Ugen k m i * F) y' a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [e, hprod]
  simp only [star_mul', Fintype.card_fin, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hk : ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ((Real.sqrt k : ℝ) : ℂ)⁻¹ = ((k : ℝ)⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    try push_cast
    try rfl
  rw [hk]
  push_cast
  ring

private lemma overlap_ge :
    (ntr (Fdamp k m η L * Fdamp k m η L)).re ^ 2 / k ≤
      (star (bellVec (Fin k)) ⬝ᵥ
        (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) *ᵥ
          bellVec (Fin k))).re := by
  obtain ⟨G, hG⟩ := exists_G k m η L
  rw [overlap_eq k m η L G hG]
  set F := Fdamp k m η L with hF
  set u := Gm k m η L G *ᵥ bellVec (Fin k) with hu
  set B : Matrix (SLmod k m) (SLmod k m) ℂ := ∑ i, Ugen k m i * F * F * (Ugen k m i)ᴴ with hB
  set Dn : ℝ := (Fintype.card (SLmod k m) : ℝ) with hDn
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast Fintype.card_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  set c : ℝ := (Real.sqrt k)⁻¹ * (Real.sqrt Dn)⁻¹ * (k : ℝ)⁻¹ with hc
  have hc2 : c ^ 2 = 1 / (k ^ 3 * Dn) := by
    rw [hc, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, Real.sq_sqrt hk0.le, Real.sq_sqrt hD0.le]
    field_simp
  -- restrict to inl-inl pairs
  have h1 : ∑ y, ∑ y', ‖u (Sum.inl y, Sum.inl y')‖ ^ 2 ≤ ∑ p, ‖u p‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ z : SLmod k m × Fin k, ∑ x', ‖u (Sum.inr z, x')‖ ^ 2 := by positivity
    refine le_trans ?_ (le_add_of_nonneg_right hnn)
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [Fintype.sum_sum_type]
    have hnn2 : 0 ≤ ∑ z : SLmod k m × Fin k, ‖u (Sum.inl y, Sum.inr z)‖ ^ 2 := by positivity
    exact le_add_of_nonneg_right hnn2
  have h2 : ∀ y y', ‖u (Sum.inl y, Sum.inl y')‖ ^ 2 = c ^ 2 * ‖B y y'‖ ^ 2 := by
    intro y y'
    rw [hu, Gm_bell_inl, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow]
  simp_rw [h2] at h1
  have h3 : ∑ y, c ^ 2 * ‖B y y‖ ^ 2 ≤ ∑ y, ∑ y', c ^ 2 * ‖B y y'‖ ^ 2 := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    exact Finset.single_le_sum (f := fun y' => c ^ 2 * ‖B y y'‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ y)
  have h4 : ∑ y, c ^ 2 * ((B y y).re) ^ 2 ≤ ∑ y, c ^ 2 * ‖B y y‖ ^ 2 := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Complex.abs_re_le_norm (B y y)
    nlinarith [abs_nonneg (B y y).re, sq_abs (B y y).re]
  have h5 : (∑ y, (B y y).re) ^ 2 ≤ Dn * ∑ y, ((B y y).re) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun y : SLmod k m => (B y y).re)
    simpa [hDn] using this
  have htrB : ∑ y, (B y y).re = k * (F * F).trace.re := by
    have : B.trace = (k : ℂ) * (F * F).trace := by
      rw [hB, Matrix.trace_sum]
      have e : ∀ i : Fin k, (Ugen k m i * F * F * (Ugen k m i)ᴴ).trace = (F * F).trace := by
        intro i
        rw [show Ugen k m i * F * F * (Ugen k m i)ᴴ = Ugen k m i * (F * F) * (Ugen k m i)ᴴ by
          simp only [mul_assoc], trace_UXU]
      simp_rw [e]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h' := congrArg Complex.re this
    rw [Matrix.trace, Complex.re_sum] at h'
    simpa using h'
  have hntr : (ntr (F * F)).re = (F * F).trace.re / Dn := by
    unfold ntr
    rw [hDn]
    rw [show ((Fintype.card (SLmod k m) : ℂ)) = (((Fintype.card (SLmod k m) : ℝ)) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
  rw [hntr]
  have key : c ^ 2 * (k * (F * F).trace.re) ^ 2 / Dn ≤ ∑ p, ‖u p‖ ^ 2 := by
    calc c ^ 2 * (k * (F * F).trace.re) ^ 2 / Dn = c ^ 2 * (∑ y, (B y y).re) ^ 2 / Dn := by rw [htrB]
      _ ≤ c ^ 2 * (Dn * ∑ y, ((B y y).re) ^ 2) / Dn := by gcongr
      _ = ∑ y, c ^ 2 * ((B y y).re) ^ 2 := by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]; congr 1; ext y; field_simp
      _ ≤ _ := h4.trans (h3.trans h1)
  calc ((F * F).trace.re / Dn) ^ 2 / k = c ^ 2 * (k * (F * F).trace.re) ^ 2 / Dn := by
        rw [hc2]; field_simp
    _ ≤ _ := key

end Kraus

section EntropyUB

private lemma log_ge_one_sub_inv (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
  rw [one_div, Real.log_inv] at this
  rw [one_div]; linarith

private lemma negMulLog_le_one_sub (s : ℝ) (hs : 0 ≤ s) : Real.negMulLog s ≤ 1 - s := by
  rcases hs.lt_or_eq with h | h
  · have := log_ge_one_sub_inv s h
    simp only [Real.negMulLog]
    have e : s * (1 - 1 / s) = s - 1 := by field_simp
    nlinarith
  · subst h; simp

private lemma xlogx_tangent (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    a * Real.log a + (Real.log a + 1) * (x - a) ≤ x * Real.log x := by
  have h := log_ge_one_sub_inv (x / a) (by positivity)
  rw [Real.log_div hx.ne' ha.ne'] at h
  have e : x * (1 - 1 / (x / a)) = x - a := by field_simp
  nlinarith

private lemma entropy_ub {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) (Ω : ι → ℂ) (hΩ : ∑ z, ‖Ω z‖ ^ 2 = 1)
    (k : ℕ) (hk2 : 2 ≤ k) (hcard : Fintype.card ι = k ^ 2) (c1 : ℝ) (hc1k : 1 / (k : ℝ) ≤ c1)
    (hc11 : c1 ≤ 1) (hov : c1 / k ≤ (star Ω ⬝ᵥ (σ *ᵥ Ω)).re) :
    vonNeumann σ ≤ 2 * Real.log k - (c1 * Real.log k - 1) / k := by
  have hH := hσ.1
  set lam := hH.eigenvalues with hlam
  have hk0 : (0 : ℝ) < k := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                               linarith
  have hk1 : (1 : ℝ) < k := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                               linarith
  have hc10 : 0 < c1 := lt_of_lt_of_le (by positivity) hc1k
  have hspec : spec σ = (Finset.univ : Finset ι).val.map lam := by
    unfold spec
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    refine Multiset.map_congr rfl (fun i _ => ?_)
    simp [hlam]
  have hvN : vonNeumann σ = ∑ i, Real.negMulLog (lam i) := by
    unfold vonNeumann
    rw [hspec, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  have h0 : ∀ i, 0 ≤ lam i := fun i => hσ.eigenvalues_nonneg i
  have h1 : ∑ i, lam i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlam]; try push_cast; try rfl
    exact_mod_cast h'
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, hcard]; positivity
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ lam hne
  set l0 := lam i0 with hl0
  -- Rayleigh bound
  have hray : (star Ω ⬝ᵥ (σ *ᵥ Ω)).re ≤ l0 := by
    have hst := hH.spectral_theorem
    set U := hH.eigenvectorUnitary with hU
    rw [Unitary.conjStarAlgAut_apply] at hst
    set w := (star (U : Matrix ι ι ℂ)) *ᵥ Ω with hw
    have hUU : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.mul_star_self_of_mem U.2
    have e1 : star Ω ⬝ᵥ (σ *ᵥ Ω) = ∑ i, ((lam i : ℝ) : ℂ) * (star (w i) * w i) := by
      conv_lhs => rw [hst]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      have : star Ω ᵥ* (U : Matrix ι ι ℂ) = star w := by
        rw [hw, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
      rw [this]
      simp only [dotProduct, mulVec_diagonal, Function.comp, Pi.star_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [hlam]; ring
    have e2 : ∑ i, ‖w i‖ ^ 2 = 1 := by
      have h := congrArg Complex.re (show star w ⬝ᵥ w = star Ω ⬝ᵥ Ω by
        rw [hw, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_eq_conjTranspose,
          conjTranspose_conjTranspose, ← star_eq_conjTranspose, hUU, one_mulVec])
      simp only [dotProduct, Pi.star_apply, Complex.re_sum] at h
      rw [← hΩ]
      convert h using 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
    rw [e1, Complex.re_sum]
    calc ∑ i, (((lam i : ℝ) : ℂ) * (star (w i) * w i)).re = ∑ i, lam i * ‖w i‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Complex.star_def, Complex.conj_mul']
          norm_cast
      _ ≤ ∑ i, l0 * ‖w i‖ ^ 2 := by
          gcongr with i _
          exact hi0 i (Finset.mem_univ _)
      _ = l0 := by rw [← Finset.mul_sum, e2, mul_one]
  have hl0a : c1 / k ≤ l0 := hov.trans hray
  have hl0pos : 0 < l0 := lt_of_lt_of_le (by positivity) hl0a
  -- tail
  set t := (Finset.univ : Finset ι).erase i0 with ht
  set nn : ℝ := ((k ^ 2 - 1 : ℕ) : ℝ) with hnn
  have hcardt : (t.card : ℝ) = nn := by
    rw [ht, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hk2' : 1 ≤ k ^ 2 - 1 := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  have hnnpos : (1 : ℝ) ≤ nn := by rw [hnn]; exact_mod_cast hk2'
  have hnn_le : nn ≤ (k : ℝ) ^ 2 := by
    rw [hnn]; push_cast [Nat.cast_sub (show 1 ≤ k ^ 2 by nlinarith)]; linarith
  set ssum := ∑ i ∈ t, lam i with hssum
  have hs : ssum = 1 - l0 := by
    rw [hssum, ht, ← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; ring
  have hs0 : 0 ≤ ssum := Finset.sum_nonneg (fun i _ => h0 i)
  have hjensen : ∑ i ∈ t, Real.negMulLog (lam i) ≤ nn * Real.negMulLog (ssum / nn) := by
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / nn) (p := lam)
      (fun i _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, hcardt]; field_simp)
      (fun i _ => Set.mem_Ici.mpr (h0 i))
    simp only [smul_eq_mul] at hj
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
    rw [show 1 / nn * ssum = ssum / nn by ring] at hj
    have := mul_le_mul_of_nonneg_left hj (show 0 ≤ nn by linarith)
    rw [← mul_assoc, mul_one_div_cancel (by linarith : nn ≠ 0), one_mul] at this
    exact this
  have htail : nn * Real.negMulLog (ssum / nn) ≤ Real.negMulLog ssum + ssum * (2 * Real.log k) := by
    rcases hs0.lt_or_eq with hsp | hsz
    · simp only [Real.negMulLog]
      rw [Real.log_div hsp.ne' (by linarith)]
      have hlog : Real.log nn ≤ 2 * Real.log k := by
        have e2 : 2 * Real.log k = Real.log ((k : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
        rw [e2]; exact Real.log_le_log (by linarith) hnn_le
      have e : nn * (-(ssum / nn) * (Real.log ssum - Real.log nn)) =
          -ssum * Real.log ssum + ssum * Real.log nn := by field_simp; ring
      rw [e]
      nlinarith
    · rw [← hsz]; simp
  have hsplit : ∑ i, Real.negMulLog (lam i) = Real.negMulLog l0 + ∑ i ∈ t, Real.negMulLog (lam i) := by
    rw [ht, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hH1 : vonNeumann σ ≤ Real.negMulLog l0 + (1 - ssum) + ssum * (2 * Real.log k) := by
    rw [hvN, hsplit]
    have := negMulLog_le_one_sub ssum hs0
    linarith
  rw [hs] at hH1
  -- final inequality
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1.le
  have ha : 0 < c1 / k := by positivity
  have htan := xlogx_tangent l0 (c1 / k) hl0pos ha
  have hka : 0 ≤ Real.log (c1 / k) + 2 * Real.log k := by
    have e2 : 2 * Real.log k = Real.log ((k : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
    rw [e2, ← Real.log_mul ha.ne' (by positivity)]
    apply Real.log_nonneg
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    have hck : 1 ≤ c1 * k := by
      have := hc1k
      rw [div_le_iff₀ hk0] at this
      linarith
    nlinarith
  have hc1log := log_ge_one_sub_inv c1 hc10
  have hc1log' : c1 - 1 ≤ c1 * Real.log c1 := by
    have e : c1 * (1 - 1 / c1) = c1 - 1 := by field_simp
    nlinarith
  have hlogck : Real.log (c1 / k) = Real.log c1 - Real.log k := Real.log_div hc10.ne' hk0.ne'
  simp only [Real.negMulLog] at hH1
  -- φ(l0) ≥ φ(a)
  have hphi : (c1 / k) * (Real.log (c1 / k) + 2 * Real.log k - 1) ≤
      l0 * (Real.log l0 + 2 * Real.log k - 1) := by
    have hm := mul_nonneg (sub_nonneg.mpr hl0a) hka
    have e1 : l0 * (Real.log l0 + 2 * Real.log k - 1) - (c1 / k) * (Real.log (c1 / k) + 2 * Real.log k - 1)
        = (l0 * Real.log l0 - ((c1 / k) * Real.log (c1 / k) + (Real.log (c1 / k) + 1) * (l0 - c1 / k)))
          + (l0 - c1 / k) * (Real.log (c1 / k) + 2 * Real.log k) := by ring
    have : 0 ≤ l0 * (Real.log l0 + 2 * Real.log k - 1) -
        (c1 / k) * (Real.log (c1 / k) + 2 * Real.log k - 1) := by
      rw [e1]; linarith
    linarith
  have hphia : (c1 * Real.log k - 1) / k ≤ (c1 / k) * (Real.log (c1 / k) + 2 * Real.log k - 1) := by
    rw [hlogck]
    rw [div_le_iff₀ hk0]
    have e : c1 / k * (Real.log c1 - Real.log k + 2 * Real.log k - 1) * k =
        c1 * Real.log c1 + c1 * Real.log k - c1 := by field_simp; ring
    rw [e]
    linarith
  have e3 : -l0 * Real.log l0 + (1 - (1 - l0)) + (1 - l0) * (2 * Real.log k) =
      2 * Real.log k - l0 * (Real.log l0 + 2 * Real.log k - 1) := by ring
  rw [e3] at hH1
  linarith

end EntropyUB

end

end ConstructiveMOE

open ConstructiveMOE in
theorem solution (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s)
    (hm : 1 ≤ m) (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L) :
    (ntr (Fdamp k m η L * Fdamp k m η L)).re ^ 2 / k ≤
        (star (bellVec (Fin k)) ⬝ᵥ
          (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) *ᵥ
            bellVec (Fin k))).re ∧
    ∀ c1 : ℝ, c1 ≤ (ntr (Fdamp k m η L * Fdamp k m η L)).re ^ 2 → 1 / (k : ℝ) ≤ c1 → c1 ≤ 1 →
      vonNeumann (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m)))) ≤
        2 * Real.log k - (c1 * Real.log k - 1) / k := by
  have hov := overlap_ge k m η L
  refine ⟨hov, fun c1 hc1 hc1k hc11 => ?_⟩
  obtain ⟨s, hs1, hks⟩ := hk
  have hk2 : 2 ≤ k := by
    rw [hks]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hΩ : ∑ z : Fin k × Fin k, ‖bellVec (Fin k) z‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have e : ∀ i : Fin k, ∑ j : Fin k, ‖bellVec (Fin k) (i, j)‖ ^ 2 = 1 / k := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [bellVec, if_true, Fintype.card_fin, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      · intro j _ hj
        simp [bellVec, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [e]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hcard : Fintype.card (Fin k × Fin k) = k ^ 2 := by simp [sq]
  have hov' : c1 / k ≤ (star (bellVec (Fin k)) ⬝ᵥ
      (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) *ᵥ
        bellVec (Fin k))).re :=
    le_trans (div_le_div_of_nonneg_right hc1 hk0.le) hov
  exact entropy_ub _ (sigma_psd k m η L) (sigma_trace k m η L) (bellVec (Fin k)) hΩ k hk2 hcard c1
    hc1k hc11 hov'
