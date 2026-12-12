-- Prove2me | solution 1 for SymBoolFunc.short_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:50.119413+00:00
-- url     : https://prove2.me/submissions/6248200b-068e-497a-8713-73869fa46fee

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem recurrenceState_add_one {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) :
    recurrenceState c h0 v (k + 1) = recurrenceTupleEquiv c h0 (recurrenceState c h0 v k) := by
  simp only [recurrenceState, add_comm k (1 : ℤ), zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- Reading the first coordinate after `j` shifts reads coordinate `j` of the old state. -/
theorem recurrenceState_coordinate {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) (j : Fin (d + 1)) :
    recurrenceState c h0 v (k + j.val) 0 = recurrenceState c h0 v k j := by
  induction j using Fin.induction generalizing k with
  | zero => simp
  | @succ j ih =>
    have he : k + (j.succ.val : ℤ) = (k + 1) + (j.castSucc.val : ℤ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, ih, recurrenceState_add_one, recurrenceTupleEquiv_castSucc]

/-- The coefficient-vector recurrence at every integer position. -/
def TwoSidedRecurrence {d : ℕ} (y : ℤ → R) (c : Fin d → R) : Prop :=
  ∀ k : ℤ, (∑ j : Fin d, y (k + j.val) * c j) = y (k + d)

/-- The two-sided extension supplied by the reversible shift. -/
noncomputable def recurrenceExtension {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) : R :=
  recurrenceState c h0 v k 0

theorem recurrenceExtension_initial {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (j : Fin (d + 1)) :
    recurrenceExtension c h0 v j.val = v j := by
  simpa only [recurrenceExtension, zero_add, recurrenceState_zero] using
    recurrenceState_coordinate c h0 v 0 j

theorem recurrenceExtension_recurrence {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    TwoSidedRecurrence (recurrenceExtension c h0 v) c := by
  intro k
  simp only [recurrenceExtension, recurrenceState_coordinate]
  rw [← recurrenceTupleEquiv_last c h0, ← recurrenceState_add_one,
    ← recurrenceState_coordinate c h0 v (k + 1) (Fin.last d)]
  congr 1
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
  ring

/-- The state associated with any solution follows the same reversible shift. -/
theorem TwoSidedRecurrence.state_add_one {d : ℕ} {y : ℤ → R} {c : Fin (d + 1) → R}
    (hy : TwoSidedRecurrence y c) (h0 : IsUnit (c 0)) (k : ℤ) :
    (fun j : Fin (d + 1) ↦ y (k + 1 + j.val)) =
      recurrenceTupleEquiv c h0 (fun j ↦ y (k + j.val)) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    rw [recurrenceTupleEquiv_last, hy k]
    congr 1
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring
  | cast j =>
    rw [recurrenceTupleEquiv_castSucc]
    congr 1
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- Consecutive initial values determine every positive and negative index. -/
theorem TwoSidedRecurrence.eq_of_initial {d : ℕ} {y z : ℤ → R}
    {c : Fin (d + 1) → R} (hy : TwoSidedRecurrence y c) (hz : TwoSidedRecurrence z c)
    (h0 : IsUnit (c 0)) (hinit : ∀ j : Fin (d + 1), y j.val = z j.val) : y = z := by
  have hstate (k : ℤ) : (fun j : Fin (d + 1) ↦ y (k + j.val)) =
      (fun j : Fin (d + 1) ↦ z (k + j.val)) := by
    induction k using Int.induction_on with
    | zero => simpa only [zero_add] using funext hinit
    | succ k ih => rw [hy.state_add_one h0, hz.state_add_one h0, ih]
    | pred k ih =>
      apply (recurrenceTupleEquiv c h0).injective
      rw [← hy.state_add_one h0, ← hz.state_add_one h0]
      simpa only [sub_add_cancel] using ih
  ext k
  simpa using congrFun (hstate k) 0

theorem exists_unique_twoSidedRecurrence {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    ∃! y : ℤ → R, TwoSidedRecurrence y c ∧ ∀ j : Fin (d + 1), y j.val = v j := by
  refine ⟨recurrenceExtension c h0 v,
    ⟨recurrenceExtension_recurrence c h0 v, recurrenceExtension_initial c h0 v⟩, ?_⟩
  intro y hy
  exact hy.1.eq_of_initial (recurrenceExtension_recurrence c h0 v) h0
    (fun j ↦ (hy.2 j).trans (recurrenceExtension_initial c h0 v j).symm)

/-- The actual monic polynomial and the solved coefficient-vector convention agree. -/
theorem twoSidedPolynomialRecurrence_iff {y : ℤ → R} {P : R[X]} (hP : P.Monic) :
    TwoSidedPolynomialRecurrence y P ↔
      TwoSidedRecurrence y (fun j : Fin P.natDegree ↦ -P.coeff j.val) := by
  have hsum (k : ℤ) : P.sum (fun j a ↦ y (k + j) * a) =
      (∑ j : Fin P.natDegree, y (k + j.val) * P.coeff j.val) + y (k + P.natDegree) := by
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _)
      (show P.degree < (P.natDegree + 1 : ℕ) from
        degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, coeff_natDegree, hP.leadingCoeff, mul_one]
  simp only [TwoSidedPolynomialRecurrence, TwoSidedRecurrence, hsum, mul_neg,
    Finset.sum_neg_distrib]
  exact forall_congr' (fun _ ↦ by constructor <;> intro h <;> linear_combination -h)

/-- A monic polynomial with unit constant coefficient has a unique two-sided
solution for arbitrary consecutive initial data over its coefficient ring. -/
theorem exists_unique_twoSidedPolynomialRecurrence (P : R[X]) (hP : P.Monic)
    (hdegree : 0 < P.natDegree) (hzero : IsUnit (P.coeff 0)) (v : Fin P.natDegree → R) :
    ∃! y : ℤ → R, TwoSidedPolynomialRecurrence y P ∧
      ∀ j : Fin P.natDegree, y j.val = v j := by
  generalize hd : P.natDegree = d at v ⊢
  cases d with
  | zero => omega
  | succ d =>
    let c : Fin (d + 1) → R := fun j ↦ -P.coeff j.val
    have h0 : IsUnit (c 0) := hzero.neg
    have hiff (y : ℤ → R) : TwoSidedPolynomialRecurrence y P ↔ TwoSidedRecurrence y c := by
      have h := twoSidedPolynomialRecurrence_iff (y := y) hP
      rw [hd] at h
      exact h
    simpa only [hiff] using exists_unique_twoSidedRecurrence c h0 v

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

/-- A solution of a regular monic recurrence vanishing at `deg P` consecutive integers is zero. -/
theorem TwoSidedPolynomialRecurrence.eq_zero_of_consecutive {P : K[X]} (hP : P.Monic)
    (h0 : P.coeff 0 ≠ 0) {w : ℤ → K} (hw : TwoSidedPolynomialRecurrence w P) (k : ℤ)
    (hz : ∀ i : ℕ, i < P.natDegree → w (k + i) = 0) : w = 0 := by
  by_cases hd : P.natDegree = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP hd
    funext m
    have := hw m
    rw [hP1, show (1 : K[X]) = C 1 from C_1.symm, Polynomial.sum_C_index] at this
    · simpa using this
    · simp
  have hshift : TwoSidedPolynomialRecurrence (fun m ↦ w (k + m)) P := by
    intro m
    have := hw (k + m)
    simpa only [add_assoc] using this
  obtain ⟨z, _, huniq⟩ := exists_unique_twoSidedPolynomialRecurrence P hP
    (Nat.pos_of_ne_zero hd) (isUnit_iff_ne_zero.mpr h0) (fun _ ↦ 0)
  have h1 := huniq (fun m ↦ w (k + m)) ⟨hshift, fun j ↦ hz j.val j.isLt⟩
  have h2 := huniq 0 ⟨fun m ↦ by simp [Polynomial.sum_def], fun _ ↦ rfl⟩
  funext m
  have := congrFun (h1.trans h2.symm) (m - k)
  simpa using this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem coeffL1Norm_eq_sum {d : ℕ} (P : ℂ[X]) (hd : P.degree < d) :
    coeffL1Norm P = ∑ j : Fin d, ‖P.coeff j.val‖ :=
  (Polynomial.sum_fin (fun _ c ↦ ‖c‖) (fun _ ↦ norm_zero) hd).symm

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem isCoprime_X_of_coeff_zero {K : Type*} [Field K] {P : K[X]} (h0 : P.coeff 0 ≠ 0) :
    IsCoprime P X := by
  refine ⟨C (P.coeff 0)⁻¹, -(C (P.coeff 0)⁻¹ * divX P), ?_⟩
  have h := X_mul_divX_add P
  calc C (P.coeff 0)⁻¹ * P + -(C (P.coeff 0)⁻¹ * divX P) * X
      = C (P.coeff 0)⁻¹ * (P - X * divX P) := by ring
    _ = C (P.coeff 0)⁻¹ * C (P.coeff 0) := by rw [← eq_sub_of_add_eq' h]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ h0, C_1]

/-- Lemma `lem:short-annihilator`. If `y` has minimal polynomial `P ∈ ℚ[z]` of degree `d ≥ 1` and
takes values in `{-1, 1}` at `3d - 1` consecutive integers, there is `A ∈ ℤ[z]` with `P ∣ A`,
`deg A < 2d`, `A(0) ≠ 0` and `‖A‖₁ ≤ 8d²`. -/
theorem short_annihilator__sol {y : ℤ → ℚ} {P : ℚ[X]} (hP : IsMinimalPolynomial y P)
    (hd : 1 ≤ P.natDegree) (b : ℤ)
    (hsign : ∀ i : ℕ, i < 3 * P.natDegree - 1 → y (b + i) = 1 ∨ y (b + i) = -1) :
    ∃ A : ℤ[X], P ∣ A.map (Int.castRingHom ℚ) ∧ A.natDegree < 2 * P.natDegree ∧
      A.coeff 0 ≠ 0 ∧ coeffL1Norm (A.map (Int.castRingHom ℂ)) ≤ 8 * (P.natDegree : ℝ) ^ 2 := by
  classical
  set d := P.natDegree with hdd
  -- the integer sign word
  let z : ℕ → ℤ := fun k ↦ if y (b + k) = 1 then 1 else -1
  have hz : ∀ k, k < 3 * d - 1 → (z k : ℚ) = y (b + k) := by
    intro k hk
    rcases hsign k hk with h | h
    · simp [z, h]
    · have : y (b + k) ≠ 1 := by rw [h]; norm_num
      simp only [z, this, ite_false]; push_cast; rw [h]
  have hzabs : ∀ k, |z k| = 1 := by intro k; by_cases h : y (b + k) = 1 <;> simp [z, h]
  -- pigeonhole on coefficient vectors
  let s : Finset (Fin (2 * d) → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc 0 (4 * d)
  let t : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (-(8 * (d : ℤ) ^ 2)) (8 * (d : ℤ) ^ 2)
  let f : (Fin (2 * d) → ℤ) → (Fin d → ℤ) := fun e i ↦ ∑ j, e j * z (i.val + j.val)
  have hcard : t.card < s.card := by
    simp only [s, t, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
    have h1 : (8 * (d : ℤ) ^ 2 + 1 - -(8 * (d : ℤ) ^ 2)).toNat = 16 * d ^ 2 + 1 := by
      rw [show 8 * (d : ℤ) ^ 2 + 1 - -(8 * (d : ℤ) ^ 2) = ((16 * d ^ 2 + 1 : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
    rw [h1, show ((4 * (d : ℤ)) + 1 - 0).toNat = 4 * d + 1 by omega, pow_mul]
    apply Nat.pow_lt_pow_left _ (by omega)
    nlinarith
  have hmaps : Set.MapsTo f s t := by
    intro e he
    simp only [s, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, Finset.coe_Icc, Set.mem_Icc,
      forall_true_left] at he
    simp only [t, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, Finset.coe_Icc, Set.mem_Icc,
      forall_true_left]
    intro i
    have hb : |∑ j, e j * z (i.val + j.val)| ≤ 8 * (d : ℤ) ^ 2 := by
      calc |∑ j, e j * z (i.val + j.val)| ≤ ∑ j : Fin (2 * d), |e j * z (i.val + j.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (2 * d), e j := by
            apply sum_congr rfl; intro j _
            rw [abs_mul, hzabs, mul_one, abs_of_nonneg (he j).1]
        _ ≤ ∑ _j : Fin (2 * d), 4 * (d : ℤ) := sum_le_sum fun j _ ↦ (he j).2
        _ = 8 * (d : ℤ) ^ 2 := by simp; ring
    exact abs_le.mp hb
  obtain ⟨e, he, e', he', hne, hfe⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [s, Fintype.mem_piFinset, Finset.mem_Icc] at he he'
  -- the difference polynomial
  let g : Fin (2 * d) → ℤ := fun j ↦ e j - e' j
  let Ahat : ℤ[X] := ∑ j : Fin (2 * d), C (g j) * X ^ j.val
  have hcoeff : ∀ j : Fin (2 * d), Ahat.coeff j.val = g j := by
    intro j
    simp only [Ahat, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h).symm hij
    · simp
  have hdeg : Ahat.degree < (2 * d : ℕ) := degree_sum_fin_lt g
  have hcoeff_le : ∀ k, |Ahat.coeff k| ≤ 4 * d := by
    intro k
    by_cases hk : k < 2 * d
    · rw [hcoeff ⟨k, hk⟩]
      have h1 := he ⟨k, hk⟩; have h2 := he' ⟨k, hk⟩
      simp only [g]; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast not_lt.mp hk))]
      simp
  have hAne : Ahat ≠ 0 := by
    intro h0; apply hne; funext j
    have := hcoeff j; rw [h0, coeff_zero] at this
    have : e j - e' j = 0 := this.symm
    linarith
  -- `Ahat(S) y` vanishes at `d` consecutive integers, hence everywhere
  set Aq := Ahat.map (Int.castRingHom ℚ)
  have hdegq : Aq.degree < (2 * d : ℕ) := (degree_map_le).trans_lt hdeg
  have hw : TwoSidedPolynomialRecurrence (aeval sequenceShift Aq y) P := by
    rw [twoSidedPolynomialRecurrence_iff_aeval, ← Module.End.mul_apply, ← map_mul, mul_comm,
      map_mul, Module.End.mul_apply, twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1, map_zero]
  have hz0 : ∀ i : ℕ, i < d → aeval sequenceShift Aq y (b + i) = 0 := by
    intro i hi
    rw [aeval_sequenceShift_apply,
      ← Polynomial.sum_fin (fun j a ↦ y (b + i + j) * a) (fun _ ↦ mul_zero _) hdegq]
    have hf := congrFun hfe ⟨i, hi⟩
    simp only [f] at hf
    have hf' : ∑ j : Fin (2 * d), g j * z (i + j.val) = 0 := by
      simp only [g, sub_mul, Finset.sum_sub_distrib, hf, sub_self]
    have hq : ((∑ j : Fin (2 * d), g j * z (i + j.val) : ℤ) : ℚ) = 0 := by rw [hf']; simp
    push_cast at hq
    rw [← hq]
    apply sum_congr rfl
    intro j _
    rw [show Aq.coeff j.val = (g j : ℚ) by simp [Aq, hcoeff]]
    rw [hz (i + j.val) (by omega),
      show b + ((i + j.val : ℕ) : ℤ) = b + i + j.val by push_cast; ring]
    ring
  have hw0 := hw.eq_zero_of_consecutive hP.1 hP.coeff_zero_ne_zero b hz0
  have hdvd : P ∣ Aq := hP.2.2 Aq (twoSidedPolynomialRecurrence_iff_aeval.mpr hw0)
  -- remove the power of `X`
  obtain ⟨A, hAeq, hnot⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Ahat hAne 0
  simp only [map_zero, sub_zero] at hAeq hnot
  set m := Ahat.rootMultiplicity 0
  have hA0 : A.coeff 0 ≠ 0 := fun h ↦ hnot (X_dvd_iff.mpr h)
  have hAne' : A ≠ 0 := fun h ↦ hA0 (by rw [h, coeff_zero])
  refine ⟨A, ?_, ?_, hA0, ?_⟩
  · have h1 : Aq = X ^ m * A.map (Int.castRingHom ℚ) := by
      simp only [Aq]; rw [hAeq, Polynomial.map_mul, Polynomial.map_pow, map_X]
    rw [h1] at hdvd
    exact ((isCoprime_X_of_coeff_zero hP.coeff_zero_ne_zero).pow_right).dvd_of_dvd_mul_left hdvd
  · have h1 : Ahat.natDegree = m + A.natDegree := by
      rw [hAeq, natDegree_mul (pow_ne_zero _ X_ne_zero) hAne', natDegree_pow, natDegree_X, mul_one]
    have h2 : Ahat.natDegree < 2 * d := (natDegree_lt_iff_degree_lt hAne).mpr hdeg
    omega
  · have hAdeg : (A.map (Int.castRingHom ℂ)).degree < (2 * d : ℕ) := by
      refine (degree_map_le).trans_lt ?_
      have h1 : Ahat.natDegree = m + A.natDegree := by
        rw [hAeq, natDegree_mul (pow_ne_zero _ X_ne_zero) hAne', natDegree_pow, natDegree_X,
          mul_one]
      have h2 : Ahat.natDegree < 2 * d := (natDegree_lt_iff_degree_lt hAne).mpr hdeg
      rw [degree_eq_natDegree hAne']; exact_mod_cast (show A.natDegree < 2 * d by omega)
    rw [coeffL1Norm_eq_sum _ hAdeg]
    have hAc : ∀ k, |A.coeff k| ≤ 4 * d := by
      intro k
      have := hcoeff_le (k + m)
      rwa [hAeq, coeff_X_pow_mul] at this
    calc ∑ j : Fin (2 * d), ‖(A.map (Int.castRingHom ℂ)).coeff j.val‖
        ≤ ∑ _j : Fin (2 * d), (4 * d : ℝ) := by
          apply sum_le_sum; intro j _
          rw [coeff_map, eq_intCast, Complex.norm_intCast]
          exact_mod_cast hAc j.val
      _ = 8 * (d : ℝ) ^ 2 := by simp; ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.short_annihilator__sol := @SymBoolFunc.short_annihilator__sol
