-- Prove2me | solution 1 for SymBoolFunc.FilterData.exists_omega
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:56.31782+00:00
-- url     : https://prove2.me/submissions/aca3cd6c-4804-4205-b1bf-defcb1478aad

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
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- The monic recurrence with coefficient vector `c`, at position `k`. -/
def RecurrenceAt (x : ℕ → K) {d : ℕ} (c : Fin d → K) (k : ℕ) : Prop :=
  (∑ j : Fin d, x (k + j.val) * c j) = x (k + d)

/-- A finite recurrence on the half-open interval `[s,e)`. -/
def RecurrenceOn (x : ℕ → K) {d : ℕ} (c : Fin d → K) (s e : ℕ) : Prop :=
  ∀ k, s ≤ k → k + d < e → RecurrenceAt x c k

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- The monic characteristic polynomial for the convention `x(k+d) = Σ x(k+j)c_j`. -/
noncomputable def recurrencePolynomial {d : ℕ} (c : Fin d → K) : K[X] :=
  X ^ d - ∑ j : Fin d, C (c j) * X ^ j.val

theorem degree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).degree = d := by
  have h := degree_sum_fin_lt c
  unfold recurrencePolynomial
  rw [degree_sub_eq_left_of_degree_lt (by simpa only [degree_X_pow] using h), degree_X_pow]

theorem natDegree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).natDegree = d :=
  natDegree_eq_of_degree_eq_some (degree_recurrencePolynomial c)

theorem monic_recurrencePolynomial {d : ℕ} (c : Fin d → K) : (recurrencePolynomial c).Monic :=
  (monic_X_pow d).sub_of_left (by simpa only [degree_X_pow] using degree_sum_fin_lt c)

theorem coeff_recurrencePolynomial_lt {d : ℕ} (c : Fin d → K) (j : Fin d) :
    (recurrencePolynomial c).coeff j.val = -c j := by
  classical
  simp [recurrencePolynomial, finsetSum_coeff, C_mul_X_pow_eq_monomial,
    coeff_monomial, Fin.val_inj, Nat.ne_of_lt j.isLt]

theorem coeff_recurrencePolynomial_top {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).coeff d = 1 := by
  have h : (recurrencePolynomial c).coeff (recurrencePolynomial c).natDegree = 1 := by
    rw [coeff_natDegree]
    exact (monic_recurrencePolynomial c).leadingCoeff
  simpa only [natDegree_recurrencePolynomial] using h

/-- Every monic polynomial has the coefficient convention used for finite recurrences. -/
theorem recurrencePolynomial_of_monic (P : K[X]) (hP : P.Monic) :
    recurrencePolynomial (fun j : Fin P.natDegree ↦ -P.coeff j.val) = P := by
  ext j
  by_cases hj : j < P.natDegree
  · simpa only [neg_neg] using
      coeff_recurrencePolynomial_lt (fun i : Fin P.natDegree ↦ -P.coeff i.val) ⟨j, hj⟩
  · by_cases he : j = P.natDegree
    · subst j
      rw [coeff_recurrencePolynomial_top, coeff_natDegree, hP.leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_recurrencePolynomial]; omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]

theorem recurrenceValue_eq_sum {d : ℕ} (x : ℕ → K) (P : K[X]) (k : ℕ)
    (hP : P.degree < d) : recurrenceValue x P k = ∑ j : Fin d, x (k + j.val) * P.coeff j.val :=
  (Polynomial.sum_fin (fun j a ↦ x (k + j) * a) (fun _ ↦ mul_zero _) hP).symm

theorem recurrenceValue_recurrencePolynomial {d : ℕ} (x : ℕ → K) (c : Fin d → K) (k : ℕ) :
    recurrenceValue x (recurrencePolynomial c) k =
      x (k + d) - ∑ j : Fin d, x (k + j.val) * c j := by
  have hdeg : (recurrencePolynomial c).degree < (d + 1 : ℕ) := by
    rw [degree_recurrencePolynomial]
    exact_mod_cast Nat.lt_succ_self d
  rw [recurrenceValue_eq_sum (d := d + 1) x _ k hdeg, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, coeff_recurrencePolynomial_lt,
    coeff_recurrencePolynomial_top, mul_neg, mul_one, Finset.sum_neg_distrib]
  ring

theorem recurrenceOn_of_polynomialRecurrenceOn {d s e : ℕ} (x : ℕ → K) (c : Fin d → K)
    (hc : PolynomialRecurrenceOn x (recurrencePolynomial c) s e) : RecurrenceOn x c s e := by
  intro k hsk hke
  have h := hc k hsk (by simpa only [natDegree_recurrencePolynomial] using hke)
  rw [recurrenceValue_recurrencePolynomial] at h
  exact (sub_eq_zero.mp h).symm

end SymBoolFunc

end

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

theorem map_twoSidedRecurrence_value {S : Type*} [CommRing S] (f : R →+* S)
    (y : ℤ → R) (P : R[X]) (k : ℤ) :
    f (P.sum (fun j a ↦ y (k + j) * a)) =
      (P.map f).sum (fun j a ↦ f (y (k + j)) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Polynomial.sum_fin (fun j a ↦ f (y (k + j)) * a) (fun _ ↦ mul_zero _)
      (degree_map_le.trans_lt hd)]
  simp only [map_sum, map_mul, coeff_map]

/-- Changing coefficient rings preserves a two-sided polynomial recurrence. -/
theorem TwoSidedPolynomialRecurrence.map {S : Type*} [CommRing S] {y : ℤ → R}
    {P : R[X]} (hy : TwoSidedPolynomialRecurrence y P) (f : R →+* S) :
    TwoSidedPolynomialRecurrence (fun k ↦ f (y k)) (P.map f) := by
  intro k
  rw [← map_twoSidedRecurrence_value, hy k, map_zero]

theorem TwoSidedPolynomialRecurrence.on_nat {K : Type*} [Field K] {P : K[X]}
    {y : ℤ → K} (hy : TwoSidedPolynomialRecurrence y P) (s e : ℕ) :
    PolynomialRecurrenceOn (fun k ↦ y k) P s e := by
  intro k _ _
  simpa only [recurrenceValue, Nat.cast_add] using hy (k : ℤ)

/-- Forward uniqueness on a finite interval uses only monicity. -/
theorem PolynomialRecurrenceOn.eq_on {K : Type*} [Field K] {P : K[X]} (hP : P.Monic)
    {x y : ℕ → K} {L : ℕ} (hx : PolynomialRecurrenceOn x P 0 L)
    (hy : PolynomialRecurrenceOn y P 0 L) (hinit : ∀ k < P.natDegree, x k = y k) :
    ∀ k < L, x k = y k := by
  let c : Fin P.natDegree → K := fun j ↦ -P.coeff j.val
  have hx' : RecurrenceOn x c 0 L := by
    apply recurrenceOn_of_polynomialRecurrenceOn
    rwa [recurrencePolynomial_of_monic P hP]
  have hy' : RecurrenceOn y c 0 L := by
    apply recurrenceOn_of_polynomialRecurrenceOn
    rwa [recurrencePolynomial_of_monic P hP]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hkd : k < P.natDegree
    · exact hinit k hkd
    let m := k - P.natDegree
    have hmk : m + P.natDegree = k := by dsimp [m]; omega
    have hxe := hx' m (by omega) (by omega)
    have hye := hy' m (by omega) (by omega)
    change (∑ j, x (m + j.val) * c j) = x (m + P.natDegree) at hxe
    change (∑ j, y (m + j.val) * c j) = y (m + P.natDegree) at hye
    rw [hmk] at hxe hye
    rw [← hxe, ← hye]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih (m + j.val) (by omega) (by omega)]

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

theorem TwoSidedPolynomialRecurrence.mul_left {P : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (Q : K[X]) :
    TwoSidedPolynomialRecurrence y (Q * P) := by
  rw [twoSidedPolynomialRecurrence_iff_aeval] at hy ⊢
  rw [map_mul, Module.End.mul_apply, hy, map_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

theorem monic_rootPart (P : ℂ[X]) (Z : Finset ℂ) : (rootPart P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

/-- The defining property of components: the component on `Z` satisfies `rootPart P Z`,
the remainder satisfies `rootCompl P Z`, and these two properties determine it. -/
theorem seqComponent_spec {P : ℂ[X]} (hP : P.Monic) {y : ℤ → ℂ}
    (hy : TwoSidedPolynomialRecurrence y P) (Z : Finset ℂ) :
    TwoSidedPolynomialRecurrence (seqComponent P Z y) (rootPart P Z) ∧
      TwoSidedPolynomialRecurrence (y - seqComponent P Z y) (rootCompl P Z) ∧
      ∀ u : ℤ → ℂ, TwoSidedPolynomialRecurrence u (rootPart P Z) →
        TwoSidedPolynomialRecurrence (y - u) (rootCompl P Z) → u = seqComponent P Z y := by
  have hPZ := monic_eq_rootPart_mul_rootCompl hP Z
  set h := isCoprime_rootPart_rootCompl P Z
  set a := Classical.choose h
  set b := Classical.choose (Classical.choose_spec h)
  have hab : a * rootPart P Z + b * rootCompl P Z = 1 :=
    Classical.choose_spec (Classical.choose_spec h)
  have hy' : aeval sequenceShift P y = 0 := twoSidedPolynomialRecurrence_iff_aeval.mp hy
  have hcomp : seqComponent P Z y = aeval sequenceShift (b * rootCompl P Z) y := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, hcomp, ← Module.End.mul_apply, ← map_mul,
      show rootPart P Z * (b * rootCompl P Z) = b * P by rw [mul_left_comm, ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · have hsub : y - seqComponent P Z y = aeval sequenceShift (a * rootPart P Z) y := by
      have : aeval sequenceShift (a * rootPart P Z) y +
          aeval sequenceShift (b * rootCompl P Z) y = y := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [hcomp]; exact (eq_sub_of_add_eq this).symm
    rw [twoSidedPolynomialRecurrence_iff_aeval, hsub, ← Module.End.mul_apply, ← map_mul,
      show rootCompl P Z * (a * rootPart P Z) = a * P by
        rw [mul_left_comm, mul_comm (rootCompl P Z), ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · intro u hu hyu
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hu hyu
    have h1 : u = aeval sequenceShift (b * rootCompl P Z) u := by
      have : aeval sequenceShift (a * rootPart P Z) u +
          aeval sequenceShift (b * rootCompl P Z) u = u := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [map_mul, Module.End.mul_apply, hu, map_zero, zero_add] at this
      exact this.symm
    have h2 : aeval sequenceShift (b * rootCompl P Z) (y - u) = 0 := by
      rw [map_mul, Module.End.mul_apply, hyu, map_zero]
    rw [map_sub, sub_eq_zero] at h2
    rw [hcomp, h1, h2]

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

/-- A polynomial of degree below `d` annihilating `y` vanishes if some `d × d` Hankel matrix of
`y` is nonsingular. -/
theorem eq_zero_of_twoSidedHankel_det_ne_zero {y : ℤ → K} {R : K[X]} {k : ℤ} {d : ℕ}
    (hdet : (twoSidedHankel y k d).det ≠ 0) (hR : TwoSidedPolynomialRecurrence y R)
    (hRd : R.degree < d) : R = 0 := by
  classical
  let g : Fin d → K := fun j ↦ R.coeff j.val
  have hg : (twoSidedHankel y k d).mulVec g = 0 := by
    funext i
    have h := hR (k + i)
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hRd] at h
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply, Pi.zero_apply, g]
    rw [← h]
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hg
  ext j
  by_cases hj : j < d
  · have := congrFun hg0 ⟨j, hj⟩
    simpa [g] using this
  · rw [coeff_eq_zero_of_degree_lt (hRd.trans_le (by exact_mod_cast not_lt.mp hj)),
      coeff_zero]

/-- Minimality is preserved by an extension of the coefficient field. -/
theorem IsMinimalPolynomial.map {L : Type*} [Field L] (φ : K →+* L) {y : ℤ → K} {P : K[X]}
    (h : IsMinimalPolynomial y P) : IsMinimalPolynomial (fun k ↦ φ (y k)) (P.map φ) := by
  classical
  have hPm : (P.map φ).Monic := h.1.map φ
  refine ⟨hPm, h.2.1.map φ, ?_⟩
  intro Q hQ
  by_cases hd : P.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero h.1 hd, Polynomial.map_one]; exact one_dvd _
  have hdeg : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  have hRrec : TwoSidedPolynomialRecurrence (fun k ↦ φ (y k)) (Q %ₘ P.map φ) := by
    have hsplit := modByMonic_add_div Q (P.map φ)
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp (h.2.1.map φ)
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift (P.map φ) (aeval sequenceShift (Q /ₘ P.map φ)
        (fun k ↦ φ (y k))) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hdet : (twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree).det ≠ 0 := by
    have h0 := twoSidedHankel_det_ne_zero h (Nat.one_le_iff_ne_zero.mpr hd) 0
    have hmap : twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree =
        (twoSidedHankel y 0 P.natDegree).map φ := by
      ext i j; simp [twoSidedHankel]
    have := RingHom.map_det φ (twoSidedHankel y 0 P.natDegree)
    rw [hmap, show (twoSidedHankel y 0 P.natDegree).map φ =
      φ.mapMatrix (twoSidedHankel y 0 P.natDegree) from rfl, ← this]
    exact (map_ne_zero φ).mpr h0
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    (by rw [← hdeg]; exact (degree_modByMonic_lt Q hPm).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hPm).mp hR0

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric Finset
open scoped ComplexConjugate

/-- `∏_{c ∈ s} (1 - c z)`. -/
noncomputable def oneSubProd (s : Multiset ℂ) : ℂ[X] := (s.map fun c ↦ 1 - C c * X).prod

theorem eval_oneSubProd (s : Multiset ℂ) (z : ℂ) :
    (oneSubProd s).eval z = (s.map fun c ↦ 1 - c * z).prod := by
  rw [oneSubProd, eval_multiset_prod, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro c _; simp

theorem roots_oneSubProd_inv (s : Multiset ℂ) (hs : ∀ α ∈ s, α ≠ 0) :
    (oneSubProd (s.map (·⁻¹))).roots = s := by
  rw [oneSubProd, Multiset.map_map, roots_multiset_prod]
  · rw [Multiset.bind_map]
    conv_rhs => rw [← Multiset.map_id' s, ← Multiset.bind_singleton]
    apply Multiset.bind_congr
    intro α hα
    simp only [Function.comp]
    have h : 1 - C α⁻¹ * X = C (-α⁻¹) * (X - C α) := by
      rw [mul_sub, ← C_mul]; field_simp [hs α hα]; simp [C_neg]; ring
    rw [h, roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero (hs α hα))), roots_X_sub_C]
  · rw [Multiset.mem_map]; rintro ⟨α, _, h⟩
    have := congrArg (eval 0) h; simp at this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem monic_rootCompl (P : ℂ[X]) (Z : Finset ℂ) : (rootCompl P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

/-- The component of a sequence on a set of roots has the corresponding factor of the minimal
polynomial as its minimal polynomial. -/
theorem IsMinimalPolynomial.component {P : ℂ[X]} {y : ℤ → ℂ} (hP : IsMinimalPolynomial y P)
    (Z : Finset ℂ) : IsMinimalPolynomial (seqComponent P Z y) (rootPart P Z) := by
  obtain ⟨h1, h2, _⟩ := seqComponent_spec hP.1 hP.2.1 Z
  refine ⟨monic_rootPart P Z, h1, fun Q hQ ↦ ?_⟩
  have hdiv : P ∣ Q * rootCompl P Z := by
    apply hP.2.2
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ h2 ⊢
    have e : (aeval sequenceShift (Q * rootCompl P Z)) y =
        (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) +
          (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) := by
      rw [← map_add]; congr 1; abel
    have e1 : (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) = 0 := by
      rw [mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    have e2 : (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) = 0 := by
      rw [map_mul, Module.End.mul_apply, h2, map_zero]
    rw [e, e1, e2, add_zero]
  have hPZ := monic_eq_rootPart_mul_rootCompl hP.1 Z
  have h' : rootPart P Z * rootCompl P Z ∣ Q * rootCompl P Z := by rw [← hPZ]; exact hdiv
  exact (mul_dvd_mul_iff_right (monic_rootCompl P Z).ne_zero).mp h'

theorem isCoprime_X_sub_C_pow_of_eval_ne {a : ℂ} {Q : ℂ[X]} (h : Q.eval a ≠ 0) (m : ℕ) :
    IsCoprime ((X - C a) ^ m) Q :=
  IsCoprime.pow_left ((Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C a)).mpr
    (fun hd ↦ h (dvd_iff_isRoot.mp hd)))

theorem isCoprime_rootPart_of_eval_ne {P Q : ℂ[X]} {Z : Finset ℂ}
    (h : ∀ a ∈ Z, Q.eval a ≠ 0) : IsCoprime (rootPart P Z) Q :=
  IsCoprime.prod_left fun a ha ↦ isCoprime_X_sub_C_pow_of_eval_ne (h a ha) _

theorem aeval_sequenceShift_eq_range (P : ℂ[X]) {K : ℕ} (hP : P.natDegree ≤ K) (y : ℤ → ℂ)
    (k : ℤ) : aeval sequenceShift P y k = ∑ i ∈ range (K + 1), P.coeff i * y (k + i) := by
  rw [aeval_sequenceShift_apply, sum_over_range' P (fun _ ↦ mul_zero _) (K + 1) (by omega)]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

theorem TwoSidedPolynomialRecurrence.shift {y : ℤ → ℂ} {P : ℂ[X]}
    (hy : TwoSidedPolynomialRecurrence y P) (c : ℤ) :
    TwoSidedPolynomialRecurrence (fun k ↦ y (k - c)) P := by
  intro k
  have := hy (k - c)
  simpa only [show ∀ j : ℕ, k + (j : ℤ) - c = k - c + j from fun j ↦ by ring] using this

theorem Standing.Z_eq_zero_of_gt {Λs : ℝ} {n : ℕ} (S : Standing Λs n) {k : ℤ} (hk : (n : ℤ) < k) :
    S.Z k = 0 := by
  unfold Standing.Z signWord
  rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; simp

theorem natDegree_oneSubProd_eq (s : Multiset ℂ) (hs : ∀ c ∈ s, c ≠ 0) :
    (oneSubProd s).natDegree = Multiset.card s := by
  rw [oneSubProd, natDegree_multiset_prod]
  · rw [Multiset.map_map]
    have : ∀ c ∈ s, ((fun p : ℂ[X] ↦ p.natDegree) ∘ fun c ↦ 1 - C c * X) c = 1 := by
      intro c hc
      simp only [Function.comp]
      rw [natDegree_sub_eq_right_of_natDegree_lt] <;> rw [natDegree_C_mul_X _ (hs c hc)]
      simp
    rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      mul_one]
  · rw [Multiset.mem_map]
    rintro ⟨c, _, h⟩
    have := congrArg (eval 0) h; simp at this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem lam_mem (i : Fin F.K) : F.lam i ∈ C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [← F.lam_spec]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

theorem lam_ne_zero (i : Fin F.K) : F.lam i ≠ 0 := by
  intro h
  have := (Multiset.mem_filter.mp (F.lam_mem i)).1
  rw [h] at this
  exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp this)

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

theorem tau_pos (i : Fin F.K) : 0 < F.tau i :=
  lt_of_lt_of_le F.sigma_pos ((le_max_right _ _).trans (F.tau_lower i))

theorem norm_mu_inv_lt (i : Fin F.K) : ‖(F.mu i)⁻¹‖ < 1 := by
  rw [FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (F.tau_pos i))

theorem Df_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : F.Df.eval z ≠ 0 := by
  rw [FilterData.Df, filterPoly, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : (F.mu i)⁻¹ * z = 1 := by linear_combination -h
  have h2 : ‖(F.mu i)⁻¹ * z‖ < 1 := by
    rw [norm_mul]
    calc ‖(F.mu i)⁻¹‖ * ‖z‖ ≤ ‖(F.mu i)⁻¹‖ := mul_le_of_le_one_right (norm_nonneg _) hz
      _ < 1 := F.norm_mu_inv_lt i
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem Df_coeff_zero : F.Df.coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]; exact F.Df_eval_ne_zero (by simp)

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

theorem Cf_eq_oneSubProd : F.Cf = oneSubProd ((Finset.univ.val.map F.lam).map (·⁻¹)) := by
  rw [FilterData.Cf, filterPoly, oneSubProd, Multiset.map_map, Multiset.map_map]; rfl

theorem roots_Cf : F.Cf.roots = C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [F.Cf_eq_oneSubProd, roots_oneSubProd_inv]
  · exact F.lam_spec
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    exact F.lam_ne_zero i

theorem Cf_ne_zero : F.Cf ≠ 0 := by
  intro h
  have : F.Cf.eval 0 = 1 := by
    rw [F.Cf_eq_oneSubProd, eval_oneSubProd]
    simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]
  rw [h, eval_zero] at this; exact zero_ne_one this

theorem retained_eval_Df_ne {a : ℂ} (ha : a ∈ F.retained) : F.Df.eval a ≠ 0 := by
  obtain ⟨ha1, ha2⟩ := F.mem_retained.mp ha
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha1
    exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha1)
  have hna : ‖a‖ ≤ Real.exp η := by
    have h1 : Real.log ‖a‖ ≤ η := (le_abs_self _).trans ha2
    calc ‖a‖ = Real.exp (Real.log ‖a‖) := (Real.exp_log (norm_pos_iff.mpr ha0)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h1
  rw [FilterData.Df, filterPoly, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : (F.mu i)⁻¹ * a = 1 := by linear_combination -h
  have hτ : η < F.tau i := by
    have := F.eta_le; have := F.sigma_pos
    have h2 := (le_max_right _ _).trans (F.tau_lower i)
    linarith
  have h2 : ‖(F.mu i)⁻¹ * a‖ < 1 := by
    rw [norm_mul, FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    exact lt_of_le_of_lt hna (Real.exp_lt_exp.mpr hτ)
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem isCoprime_Pret_Df : IsCoprime F.Pret F.Df :=
  isCoprime_rootPart_of_eval_ne fun _ ha ↦ F.retained_eval_Df_ne ha

theorem yret_minimal : IsMinimalPolynomial F.yret F.Pret :=
  C.minimal_complex.component F.retained

theorem hermite_spec : F.Pret ∣ F.Df * F.hermite - F.Cf := by
  apply Classical.epsilon_spec (p := fun R : ℂ[X] ↦ F.Pret ∣ F.Df * R - F.Cf)
  obtain ⟨u, w, h⟩ := F.isCoprime_Pret_Df
  exact ⟨w * F.Cf, ⟨-u * F.Cf, by linear_combination F.Cf * h⟩⟩

theorem aeval_Pret_yret : aeval sequenceShift F.Pret F.yret = 0 :=
  twoSidedPolynomialRecurrence_iff_aeval.mp F.yret_minimal.2.1

theorem Df_v : aeval sequenceShift F.Df F.v = aeval sequenceShift F.Cf F.yret := by
  obtain ⟨q, hq⟩ := F.hermite_spec
  rw [FilterData.v, ← Module.End.mul_apply, ← map_mul,
    show F.Df * F.hermite = F.Cf + F.Pret * q by linear_combination hq, map_add,
    LinearMap.add_apply, mul_comm, map_mul, Module.End.mul_apply, F.aeval_Pret_yret, map_zero,
    add_zero]

theorem rootCompl_dvd_Cf : rootCompl C.Pc F.retained ∣ F.Cf := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hab)))
  · intro a ha
    rw [Finset.mem_sdiff, Multiset.mem_toFinset] at ha
    rw [le_rootMultiplicity_iff F.Cf_ne_zero |>.symm, ← count_roots, ← count_roots, F.roots_Cf,
      Multiset.count_filter_of_pos]
    have : ¬ rootDrift a ≤ η := fun h ↦ ha.2 (F.mem_retained.mpr ⟨ha.1, h⟩)
    linarith [not_le.mp this]

theorem Cf_y_eq : aeval sequenceShift F.Cf C.yc = aeval sequenceShift F.Cf F.yret := by
  obtain ⟨-, h2, -⟩ := seqComponent_spec C.Pc_monic C.minimal_complex.2.1 F.retained
  rw [twoSidedPolynomialRecurrence_iff_aeval] at h2
  obtain ⟨q, hq⟩ := F.rootCompl_dvd_Cf
  have : aeval sequenceShift F.Cf (C.yc - F.yret) = 0 := by
    rw [hq, mul_comm, map_mul, Module.End.mul_apply]
    change aeval sequenceShift q (aeval sequenceShift (rootCompl C.Pc F.retained)
      (C.yc - seqComponent C.Pc F.retained C.yc)) = 0
    rw [h2, map_zero]
  rw [map_sub, sub_eq_zero] at this
  exact this

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem Df_eq_oneSubProd : F.Df = oneSubProd ((Finset.univ.val.map F.mu).map (·⁻¹)) := by
  rw [FilterData.Df, filterPoly, oneSubProd, Multiset.map_map, Multiset.map_map]; rfl

theorem mu_ne_zero (i : Fin F.K) : F.mu i ≠ 0 := by
  rw [FilterData.mu]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

theorem natDegree_Df : F.Df.natDegree = F.K := by
  rw [F.Df_eq_oneSubProd, natDegree_oneSubProd_eq]
  · simp
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact inv_ne_zero (F.mu_ne_zero i)

theorem natDegree_Cf : F.Cf.natDegree = F.K := by
  rw [F.Cf_eq_oneSubProd, natDegree_oneSubProd_eq]
  · simp
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact inv_ne_zero (F.lam_ne_zero i)

theorem coeff_zero_Cf : F.Cf.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, F.Cf_eq_oneSubProd, eval_oneSubProd]
  simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]

theorem coeff_zero_Df : F.Df.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, F.Df_eq_oneSubProd, eval_oneSubProd]
  simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]

/-- The truncated generating polynomial `∑_{j ≤ n} φ_j z^j`. -/
noncomputable def Gtrunc : ℂ[X] :=
  ∑ j ∈ range (n + 1), Polynomial.C (F.phi j) * Polynomial.X ^ j

theorem coeff_Gtrunc (j : ℕ) : F.Gtrunc.coeff j = if j < n + 1 then F.phi j else 0 := by
  rw [Gtrunc, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]; simp [mem_range]

theorem X_eq_aeval : F.X = aeval sequenceShift F.Gtrunc S.Z := by
  funext k
  rw [aeval_sequenceShift_eq_range F.Gtrunc (K := n) ?_, FilterData.X]
  · apply sum_congr rfl; intro j hj
    simp only [F.coeff_Gtrunc, mem_range.mp hj, ↓reduceIte]
  · rw [Gtrunc]
    refine (natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))

/-- `(𝒟(S) X)_k = (𝒞(S) Z)_k` for `k ≥ 0`. -/
theorem Df_X_eq {k : ℤ} (hk : 0 ≤ k) :
    aeval sequenceShift F.Df F.X k = aeval sequenceShift F.Cf S.Z k := by
  rw [F.X_eq_aeval, ← Module.End.mul_apply, ← map_mul, ← sub_eq_zero, ← Pi.sub_apply,
    ← LinearMap.sub_apply, ← map_sub, aeval_sequenceShift_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp only
  by_cases hj : j ≤ n
  · rw [coeff_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← rationalCoeff_convolution F.Cf F.Df F.Df_coeff_zero j]
    have : ∑ x ∈ range (j + 1), F.Df.coeff x * F.Gtrunc.coeff (j - x) =
        ∑ i ∈ range (j + 1), F.Df.coeff i * rationalCoeff F.Cf F.Df (j - i) := by
      apply sum_congr rfl; intro i hi
      have : j - i < n + 1 := by omega
      simp only [F.coeff_Gtrunc, this, ↓reduceIte]; rfl
    rw [this, sub_self, mul_zero]
  · have : (n : ℤ) < k + j := by omega
    rw [S.Z_eq_zero_of_gt this, zero_mul]

theorem Y_identity {k : ℤ} (hk : 0 ≤ k) :
    aeval sequenceShift F.Df (F.X - F.v) k = aeval sequenceShift F.Cf (S.Z - C.yc) k := by
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, F.Df_X_eq hk, F.Df_v, ← F.Cf_y_eq]

theorem Cf_window_zero {k : ℤ} (hk : (W.t : ℤ) < k) (hkK : k + F.K < (n : ℤ) - W.t) :
    aeval sequenceShift F.Cf (S.Z - C.yc) k = 0 := by
  rw [aeval_sequenceShift_eq_range F.Cf (K := F.K) F.natDegree_Cf.le]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  rw [Pi.sub_apply, W.agree (k + i) (by omega) (by omega), sub_self, mul_zero]

theorem aeval_C_mul_apply (c : ℂ) (P : ℂ[X]) (y : ℤ → ℂ) (k : ℤ) :
    aeval sequenceShift (Polynomial.C c * P) y k = c * aeval sequenceShift P y k := by
  rw [map_mul, Module.End.mul_apply, aeval_C]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Lemma `lem:filter-properties`(d), (e): the outward modes `ω`. -/
theorem exists_omega__sol (hK : F.K + 1 < W.u) : ∃ ω : ℤ → ℂ, TwoSidedPolynomialRecurrence ω F.Df ∧
    (∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.X k = F.v k + ω k) ∧
    F.X W.t - F.v W.t = W.e + ω W.t := by
  set Y := F.X - F.v with hY
  have hu : W.u = n - 2 * W.t := rfl
  have h2t := W.two_t_lt
  have hwin : ∀ k : ℤ, (W.t : ℤ) < k → k + F.K < (n : ℤ) - W.t →
      aeval sequenceShift F.Df Y k = 0 := fun k hk hkK ↦ by
    rw [F.Y_identity (by omega), F.Cf_window_zero hk hkK]
  have hat : aeval sequenceShift F.Df Y W.t = W.e := by
    rw [F.Y_identity (by omega), aeval_sequenceShift_eq_range F.Cf (K := F.K) F.natDegree_Cf.le,
      sum_range_succ']
    have h0 : ∑ i ∈ range F.K, F.Cf.coeff (i + 1) * (S.Z - C.yc) (W.t + ((i + 1 : ℕ) : ℤ)) = 0 := by
      apply sum_eq_zero; intro i hi
      have hi' := mem_range.mp hi
      rw [Pi.sub_apply, W.agree _ (by omega) (by omega), sub_self, mul_zero]
    rw [h0, zero_add, F.coeff_zero_Cf, one_mul, Pi.sub_apply, Nat.cast_zero, add_zero]
    rfl
  by_cases hK0 : F.K = 0
  · have hD1 : F.Df.natDegree ≤ 0 := by rw [F.natDegree_Df, hK0]
    have hYk : ∀ k : ℤ, 0 ≤ k → aeval sequenceShift F.Df Y k = Y k := by
      intro k _
      rw [aeval_sequenceShift_eq_range F.Df hD1, sum_range_one, F.coeff_zero_Df, one_mul,
        Nat.cast_zero, add_zero]
    refine ⟨0, fun k ↦ by simp [Polynomial.sum], fun k hk1 hk2 ↦ ?_, ?_⟩
    · have := hwin k hk1 (by rw [hK0]; simpa using hk2)
      rw [hYk k (by omega), hY, Pi.sub_apply, sub_eq_zero] at this
      rw [this, Pi.zero_apply, add_zero]
    · rw [hYk W.t (by omega), hY, Pi.sub_apply] at hat
      rw [hat, Pi.zero_apply, add_zero]
  -- the monic normalization of `𝒟`
  have hlc : F.Df.leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]; intro h
    have := F.coeff_zero_Df; rw [h, coeff_zero] at this; exact zero_ne_one this
  set P' := Polynomial.C F.Df.leadingCoeff⁻¹ * F.Df with hP'
  have hP'm : P'.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hP'deg : P'.natDegree = F.K := by rw [hP', natDegree_C_mul (inv_ne_zero hlc), F.natDegree_Df]
  have hP'0 : IsUnit (P'.coeff 0) := by
    rw [hP', coeff_C_mul, F.coeff_zero_Df, mul_one]; exact (inv_ne_zero hlc).isUnit
  obtain ⟨ω₀, ⟨hω₀, hinit⟩, -⟩ := exists_unique_twoSidedPolynomialRecurrence P' hP'm
    (by omega) hP'0 (fun j ↦ Y (W.t + 1 + j.val))
  set ω : ℤ → ℂ := fun k ↦ ω₀ (k - (W.t + 1)) with hωdef
  have hωD : TwoSidedPolynomialRecurrence ω F.Df := by
    have h := (hω₀.shift (W.t + 1)).mul_left (Polynomial.C F.Df.leadingCoeff)
    rwa [hP', ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1, one_mul] at h
  -- agreement on `I`
  set L := W.u - 1
  have hx : PolynomialRecurrenceOn (fun j : ℕ ↦ Y (W.t + 1 + j)) P' 0 L := by
    intro j _ hj
    rw [hP'deg] at hj
    have e : recurrenceValue (fun j : ℕ ↦ Y (W.t + 1 + j)) P' j =
        aeval sequenceShift P' Y (W.t + 1 + j) := by
      rw [recurrenceValue, aeval_sequenceShift_apply]
      congr 1; funext i a; push_cast; ring_nf
    rw [e, hP', aeval_C_mul_apply, hwin _ (by omega) (by omega), mul_zero]
  have hy : PolynomialRecurrenceOn (fun j : ℕ ↦ ω₀ j) P' 0 L := hω₀.on_nat 0 L
  have heq := PolynomialRecurrenceOn.eq_on hP'm hx hy (fun j hj ↦ (hinit ⟨j, hj⟩).symm)
  have hagree : ∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → Y k = ω k := by
    intro k hk1 hk2
    have h := heq (k - W.t - 1).toNat (by omega)
    have e1 : (W.t : ℤ) + 1 + ((k - W.t - 1).toNat : ℕ) = k := by omega
    have e2 : k - (W.t + 1) = (((k - W.t - 1).toNat : ℕ) : ℤ) := by omega
    simp only [e1] at h
    rw [h, hωdef]; simp only [e2]
  refine ⟨ω, hωD, fun k hk1 hk2 ↦ ?_, ?_⟩
  · have := hagree k hk1 hk2
    rw [hY, Pi.sub_apply] at this
    rw [← this]; ring
  · -- split off the `i = 0` term at `t`
    have hsplit : ∀ w : ℤ → ℂ, aeval sequenceShift F.Df w W.t = w W.t +
        ∑ i ∈ range F.K, F.Df.coeff (i + 1) * w (W.t + ((i + 1 : ℕ) : ℤ)) := by
      intro w
      rw [aeval_sequenceShift_eq_range F.Df F.natDegree_Df.le, sum_range_succ', F.coeff_zero_Df,
        one_mul, Nat.cast_zero, add_zero, add_comm]
    have hω0 : aeval sequenceShift F.Df ω W.t = 0 := by
      rw [aeval_sequenceShift_apply]; exact hωD W.t
    have hsum : ∑ i ∈ range F.K, F.Df.coeff (i + 1) * Y (W.t + ((i + 1 : ℕ) : ℤ)) =
        ∑ i ∈ range F.K, F.Df.coeff (i + 1) * ω (W.t + ((i + 1 : ℕ) : ℤ)) := by
      apply sum_congr rfl; intro i hi
      have hi' := mem_range.mp hi
      rw [hagree _ (by omega) (by omega)]
    rw [hsplit, hsum] at hat
    rw [hsplit] at hω0
    have : Y W.t = W.e + ω W.t := by linear_combination hat - hω0
    rw [hY, Pi.sub_apply] at this
    exact this

end FilterData

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.FilterData.exists_omega__sol := @SymBoolFunc.FilterData.exists_omega__sol
