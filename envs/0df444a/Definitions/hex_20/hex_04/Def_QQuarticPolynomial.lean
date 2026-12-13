-- Prove2me | Definitions.hex_20.hex_04.Def_QQuarticPolynomial
-- name    : QQuarticPolynomial
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:11:33.866119+00:00
-- url     : https://prove2.me/theorems/2004496b-4320-5f65-aba5-5effd5e9bbd8
-- title:
--   Q module Quartic.Polynomial
-- statement:
--   The finite exact profile of Brox's v45 quartic P in 257 variables: 229 rows, total degree 4, 3679 support monomials, unit input^4 coefficient, content one, and coefficient bound 149^19366 attained. This is the separable profile lemma only; it does not assert that P defines the integers in Q. mvp593/math z-diophantine-in-q (Brox).
-- source:
--   mvp593/math z-diophantine-in-q (Apache-2.0; Max Petersen; polynomial/row-system data by José Brox, CC BY 4.0). Retargeted to Lean v4.33.1/Mathlib 0df444a (noncomputable exponent def).

import Definitions.hex_c9.hex_31.Def_QQuarticData
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Quartic
open MvPolynomial
set_option maxRecDepth 16000
set_option autoImplicit false

abbrev Profile := Int × Int × Int
abbrev Entry (n : Nat) := List (Fin n) × Profile

def Profile.value (p : Profile) (c : Int) : Int := p.1 + c * (p.2.1 + c * p.2.2)

noncomputable def exponent {n : Nat} (m : List (Fin n)) : Fin n →₀ Nat :=
  (m : Multiset (Fin n)).toFinsupp

abbrev coeff {n : Nat} (d : Fin n →₀ Nat) (p : MvPolynomial (Fin n) Int) := p.coeff d

noncomputable def fromProfiles {n : Nat} (c : Int) (xs : List (Entry n)) : MvPolynomial (Fin n) Int :=
  (xs.map fun (m, p) => monomial (exponent m) (p.value c)).sum

/-- Table indices are one-based; Lean indices are zero-based. -/
def input : Fin 257 := 0

def parameter : Int := 149 ^ 9682

/-- The actual v45 table, with the three parameter slots collected per monomial. -/
noncomputable def P : MvPolynomial (Fin 257) Int := fromProfiles parameter v45Profiles

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem v45Rows_count : v45Rows.length = 229 := by decide +kernel

theorem exponent_inj {n : Nat} {m m' : List (Fin n)}
    (hm : m.SortedLE) (hm' : m'.SortedLE) (h : exponent m = exponent m') : m = m' :=
  (Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h)).eq_of_sortedLE hm hm'

theorem coeff_absent {n : Nat} (c : Int) (xs : List (Entry n)) (d : Fin n →₀ Nat)
    (h : d ∉ xs.map (exponent ∘ Prod.fst)) : coeff d (fromProfiles c xs) = 0 := by
  induction xs with
  | nil => simp [fromProfiles, coeff]
  | cons a xs ih =>
    rcases a with ⟨m, p⟩
    simp only [List.map_cons, List.mem_cons, Function.comp_apply, not_or] at h
    change (monomial (exponent m) (p.value c) + fromProfiles c xs).coeff d = 0
    simp [Ne.symm h.1, ih h.2]

theorem coeff_present {n : Nat} (c : Int) (xs : List (Entry n))
    (hd : (xs.map (exponent ∘ Prod.fst)).Nodup) (a : Entry n) (ha : a ∈ xs) :
    coeff (exponent a.1) (fromProfiles c xs) = a.2.value c := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases b with ⟨m, p⟩
    simp only [List.map_cons, Function.comp_apply, List.nodup_cons] at hd
    rcases List.mem_cons.mp ha with rfl | ha
    · change (monomial (exponent m) (p.value c) + fromProfiles c xs).coeff (exponent m) = p.value c
      simp [coeff_absent c xs (exponent m) hd.1]
    · have hne : exponent m ≠ exponent a.1 := by
        intro h
        exact hd.1 (h.symm ▸ List.mem_map_of_mem (f := exponent ∘ Prod.fst) ha)
      have hh := ih hd.2 ha
      change (monomial (exponent m) (p.value c) + fromProfiles c xs).coeff (exponent a.1) = _
      simp [hne, hh]

theorem profiles_support {n : Nat} (c : Int) (xs : List (Entry n))
    (hd : (xs.map (exponent ∘ Prod.fst)).Nodup) (h₀ : ∀ a ∈ xs, a.2.value c ≠ 0) :
    (fromProfiles c xs).support = (xs.map (exponent ∘ Prod.fst)).toFinset := by
  classical
  ext d
  simp only [List.mem_toFinset, MvPolynomial.mem_support_iff]
  constructor
  · exact fun h => by_contra (fun hn => h (coeff_absent c xs d hn))
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    change coeff (exponent a.1) (fromProfiles c xs) ≠ 0
    exact (coeff_present c xs hd a ha).symm ▸ h₀ a ha

def ceilC : Int := 149 ^ 13

def nonnegativeFrom (l : Int) (p : Profile) : Prop :=
  0 ≤ p.value l ∧ 0 ≤ p.2.1 + 2*l*p.2.2 ∧ 0 ≤ p.2.2

instance (l : Int) (p : Profile) : Decidable (nonnegativeFrom l p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def strictFrom (l : Int) (p : Profile) : Prop :=
  0 < p.value l ∧ 0 ≤ p.2.1 + 2*l*p.2.2 ∧ 0 ≤ p.2.2

instance (l : Int) (p : Profile) : Decidable (strictFrom l p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def negProfile (p : Profile) : Profile := (-p.1, -p.2.1, -p.2.2)
def heightProfile (p : Profile) : Profile := (p.1, p.2.1, 22201 + p.2.2)

theorem shift_value (p : Profile) (l c : Int) :
    p.value c = p.value l + (c-l) * (p.2.1 + 2*l*p.2.2 + (c-l)*p.2.2) := by
  unfold Profile.value
  ring

theorem shift_nonnegative (p : Profile) (l c : Int) (hl : l ≤ c)
    (h₁ : 0 ≤ p.2.1 + 2*l*p.2.2) (h₂ : 0 ≤ p.2.2) :
    p.value l ≤ p.value c := by
  rw [shift_value p l c]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl)
    (add_nonneg h₁ (mul_nonneg (sub_nonneg.mpr hl) h₂)))

def profileOK (a : Entry 257) : Bool :=
  decide (a.1.SortedLE ∧ a.1.length ≤ 4 ∧
    (strictFrom 149 a.2 ∨ strictFrom 149 (negProfile a.2)) ∧
    nonnegativeFrom ceilC (heightProfile a.2) ∧
    nonnegativeFrom ceilC (heightProfile (negProfile a.2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem profiles_ok : v45Profiles.all profileOK = true := by decide +kernel

theorem entry_ok (a : Entry 257) (ha : a ∈ v45Profiles) :
    a.1.SortedLE ∧ a.1.length ≤ 4 ∧
    (strictFrom 149 a.2 ∨ strictFrom 149 (negProfile a.2)) ∧
    nonnegativeFrom ceilC (heightProfile a.2) ∧
    nonnegativeFrom ceilC (heightProfile (negProfile a.2)) :=
  of_decide_eq_true (List.all_eq_true.mp profiles_ok a ha)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem profile_order : (v45Profiles.map Prod.fst).IsChain (· < ·) := by decide +kernel

theorem exponents_distinct : (v45Profiles.map (exponent ∘ Prod.fst)).Nodup := by
  rw [← List.map_map]
  apply List.Nodup.map_on
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    exact exponent_inj (entry_ok a' ha').1 (entry_ok b' hb').1 hab
  · exact List.nodup_iff_pairwise_ne.mpr
      ((List.isChain_iff_pairwise.mp profile_order).imp fun h => ne_of_lt h)

theorem parameter_ge : ceilC ≤ parameter := by
  unfold ceilC parameter
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem parameter_ge149 : (149 : Int) ≤ parameter := by
  apply le_trans _ parameter_ge
  decide

theorem coefficient_nonzero (a : Entry 257) (ha : a ∈ v45Profiles) :
    a.2.value parameter ≠ 0 := by
  rcases (entry_ok a ha).2.2.1 with h | h
  · exact ne_of_gt (h.1.trans_le (shift_nonnegative _ _ _ parameter_ge149 h.2.1 h.2.2))
  · have hp := h.1.trans_le (shift_nonnegative _ _ _ parameter_ge149 h.2.1 h.2.2)
    intro hz
    have hneg : (negProfile a.2).value parameter = -a.2.value parameter := by
      unfold negProfile Profile.value; ring
    rw [hneg, hz, neg_zero] at hp
    exact (lt_irrefl _ hp).elim

theorem P_support : P.support = (v45Profiles.map (exponent ∘ Prod.fst)).toFinset :=
  profiles_support _ _ exponents_distinct coefficient_nonzero

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem profile_count : v45Profiles.length = 3679 := by decide +kernel

theorem P_support_card : P.support.card = 3679 := by
  rw [P_support, List.toFinset_card_of_nodup exponents_distinct, List.length_map, profile_count]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem input_entry : ([input, input, input, input], (1, 0, 0)) ∈ v45Profiles := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem height_entry : ([165, 165], (0, 0, 22201)) ∈ v45Profiles := by
  decide +kernel

theorem P_totalDegree : P.totalDegree = 4 := by
  rw [totalDegree_eq, P_support]
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    simpa [Function.comp_apply, exponent] using (entry_ok a ha).2.1
  · have h : exponent [input, input, input, input] ∈
        (v45Profiles.map (exponent ∘ Prod.fst)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem input_entry)
    simpa [exponent] using (Finset.le_sup (f := fun m => Multiset.card (Finsupp.toMultiset m)) h)

theorem P_unit_coefficient : coeff (exponent [input, input, input, input]) P = 1 := by
  unfold P
  have h₁ := coeff_present parameter v45Profiles exponents_distinct
    ([input, input, input, input], (1, 0, 0)) input_entry
  dsimp only at h₁
  have h₂ (c : Int) : Profile.value (1, 0, 0) c = 1 := by simp [Profile.value]
  exact Eq.trans h₁ (h₂ parameter)

theorem height_value : (22201 : Int) * parameter ^ 2 = 149 ^ 19366 := by
  have h : (22201 : Int) = 149 ^ 2 := by decide
  rw [h, parameter, ← pow_mul, ← pow_add]

theorem profile_bound (p : Profile) (c : Int) (hc : ceilC ≤ c)
    (h₁ : nonnegativeFrom ceilC (heightProfile p))
    (h₂ : nonnegativeFrom ceilC (heightProfile (negProfile p))) :
    |p.value c| ≤ 22201 * c ^ 2 := by
  rw [abs_le]
  have nn₁ := h₁.1.trans (shift_nonnegative _ _ _ hc h₁.2.1 h₁.2.2)
  have nn₂ := h₂.1.trans (shift_nonnegative _ _ _ hc h₂.2.1 h₂.2.2)
  have e₁ : (heightProfile p).value c = 22201 * c ^ 2 + p.value c := by
    unfold heightProfile Profile.value; ring
  have e₂ : (heightProfile (negProfile p)).value c = 22201 * c ^ 2 - p.value c := by
    unfold heightProfile negProfile Profile.value; ring
  rw [e₁] at nn₁
  rw [e₂] at nn₂
  exact ⟨by linarith only [nn₁], by linarith only [nn₂]⟩

theorem polynomial_bound {xs : List (Entry 257)} (c : Int)
    (hd : (xs.map (exponent ∘ Prod.fst)).Nodup)
    (hb : ∀ a ∈ xs, |Profile.value a.2 c| ≤ 22201 * c ^ 2) (d : Fin 257 →₀ Nat) :
    |coeff d (fromProfiles c xs)| ≤ 22201 * c ^ 2 := by
  by_cases h : d ∈ xs.map (exponent ∘ Prod.fst)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    change |coeff (exponent a.1) (fromProfiles c xs)| ≤ _
    rw [coeff_present c xs hd a ha]
    exact hb a ha
  · rw [coeff_absent c xs d h, abs_zero]
    positivity

theorem P_coeff_le (d : Fin 257 →₀ Nat) : |coeff d P| ≤ (149 : Int) ^ 19366 :=
  height_value ▸ polynomial_bound parameter exponents_distinct
    (fun a ha => profile_bound a.2 parameter parameter_ge (entry_ok a ha).2.2.2.1
      (entry_ok a ha).2.2.2.2) d

theorem P_coeff_attained : ∃ d, |coeff d P| = (149 : Int) ^ 19366 := by
  unfold P
  have h₁ := coeff_present parameter v45Profiles exponents_distinct ([165, 165], (0, 0, 22201)) height_entry
  dsimp only at h₁
  have h₂ (c : Int) : Profile.value (0, 0, 22201) c = 22201 * c ^ 2 := by
    unfold Profile.value; ring
  have h₃ := (h₁.trans (h₂ parameter)).trans height_value
  have hp : 0 ≤ (149 : Int) ^ 19366 := by positivity
  refine ⟨exponent [165, 165], ?_⟩
  exact Eq.trans (congrArg abs h₃) (abs_of_nonneg hp)

/-- Every common divisor of all coefficients is a unit; this is the
integer-content-one statement, not just a nonzero-coefficient assertion. -/
theorem P_content_one (z : Int) (hz : ∀ d, z ∣ coeff d P) : z = 1 ∨ z = -1 := by
  have hdiv : z ∣ 1 := by
    simpa [P_unit_coefficient] using hz (exponent [input, input, input, input])
  rcases hdiv with ⟨k, hk⟩
  have hmul : z * k = 1 := hk.symm
  rcases (Int.mul_eq_one_iff_eq_one_or_neg_one).mp hmul with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

end Quartic


