-- Prove2me | solution 1 for JakulinBratko.eq5_three_way
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:29:18.214192+00:00
-- url     : https://prove2.me/submissions/3cfa9343-02d9-412b-bd7e-0c33e1ebe0f3

import Definitions.hex_a0.hex_cc.Def_JakulinBratko_IsLaw
import Definitions.hex_29.hex_f2.Def_JakulinBratko_I
import Definitions.hex_bd.hex_6c.Def_JakulinBratko_miSum
import Definitions.hex_e6.hex_2e.Def_JakulinBratko_cmiSum

set_option autoImplicit false

noncomputable section

namespace JakulinBratko

open Finset BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- `H(∅) = 0`: the empty set of attributes has a single assignment of total mass one. -/
lemma H_empty (P : (∀ i, α i) → ℝ) (hP : IsLaw P) : H P ∅ = 0 := by
  have h1 : ∀ s : (∀ i : (∅ : Finset ι), α i),
      (∑ a with (∅ : Finset ι).restrict a = s, P a) = 1 := by
    intro s
    have hfil : Finset.univ.filter (fun a : (∀ i, α i) => (∅ : Finset ι).restrict a = s)
        = Finset.univ := by
      refine Finset.filter_true_of_mem (fun a _ => ?_)
      funext i
      exact ((Finset.eq_empty_iff_forall_notMem.mp rfl) (i : ι) i.2).elim
    simpa [hfil] using hP.2
  simp [H, marg, h1, Real.logb_one]


end JakulinBratko
namespace P2M09d109JakulinThree
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

lemma sum_marg_function (P : (∀ i, α i) → ℝ) (S : Finset ι)
    (f : (∀ i : S, α i) → ℝ) :
    (∑ s, marg P S s * f s) = ∑ a, P a * f (S.restrict a) := by
  classical
  simp only [marg, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp

lemma H_full (P : (∀ i, α i) → ℝ) (S : Finset ι) :
    H P S = -∑ a, P a * Real.logb 2 (marg P S (S.restrict a)) := by
  exact congrArg Neg.neg (sum_marg_function P S (fun s => Real.logb 2 (marg P S s)))

lemma marg_pos_of_pos (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (S : Finset ι) (a : ∀ i, α i) (ha : 0 < P a) :
    0 < marg P S (fun i => a i) := by
  apply lt_of_lt_of_le ha
  exact Finset.single_le_sum (fun b hb => hP.1 b) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)

lemma mi_entropy (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (R Y : Finset ι) :
    miSum P R Y = H P R + H P Y - H P (R ∪ Y) := by
  classical
  unfold miSum
  rw [sum_marg_function, H_full, H_full, H_full]
  change (∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i) /
    (marg P R (fun i => a i) * marg P Y (fun i => a i)))) =
      -(∑ a, P a * Real.logb 2 (marg P R (fun i => a i))) +
      -(∑ a, P a * Real.logb 2 (marg P Y (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i)))
  have hsum : (∑ a, P a * Real.logb 2
      (marg P (R ∪ Y) (fun i => a i) /
        (marg P R (fun i => a i) * marg P Y (fun i => a i)))) =
      (∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i))) -
        ∑ a, P a * Real.logb 2 (marg P R (fun i => a i)) -
        ∑ a, P a * Real.logb 2 (marg P Y (fun i => a i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hzero : P a = 0
    · simp [hzero]
    · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hzero)
      have hR := ne_of_gt (marg_pos_of_pos P hP R a hp)
      have hY := ne_of_gt (marg_pos_of_pos P hP Y a hp)
      rw [Real.logb_div (ne_of_gt (marg_pos_of_pos P hP (R ∪ Y) a hp))
        (mul_ne_zero hR hY), Real.logb_mul hR hY]
      ring
  rw [hsum]
  ring

lemma cmi_entropy (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (R Y Z : Finset ι) :
    cmiSum P R Y Z = H P (R ∪ Z) + H P (Y ∪ Z) - H P Z - H P (R ∪ Y ∪ Z) := by
  classical
  unfold cmiSum
  rw [sum_marg_function, H_full, H_full, H_full, H_full]
  change (∑ a, P a * Real.logb 2 (marg P (R ∪ Y ∪ Z) (fun i => a i) * marg P Z (fun i => a i) /
    (marg P (R ∪ Z) (fun i => a i) * marg P (Y ∪ Z) (fun i => a i)))) =
      -(∑ a, P a * Real.logb 2 (marg P (R ∪ Z) (fun i => a i))) +
      -(∑ a, P a * Real.logb 2 (marg P (Y ∪ Z) (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P Z (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y ∪ Z) (fun i => a i)))
  have hsum : (∑ a, P a * Real.logb 2
      (marg P (R ∪ Y ∪ Z) (fun i => a i) * marg P Z (fun i => a i) /
        (marg P (R ∪ Z) (fun i => a i) * marg P (Y ∪ Z) (fun i => a i)))) =
      (∑ a, P a * Real.logb 2 (marg P (R ∪ Y ∪ Z) (fun i => a i))) +
        (∑ a, P a * Real.logb 2 (marg P Z (fun i => a i))) -
        (∑ a, P a * Real.logb 2 (marg P (R ∪ Z) (fun i => a i))) -
        ∑ a, P a * Real.logb 2 (marg P (Y ∪ Z) (fun i => a i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hzero : P a = 0
    · simp [hzero]
    · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hzero)
      have hR := ne_of_gt (marg_pos_of_pos P hP (R ∪ Z) a hp)
      have hY := ne_of_gt (marg_pos_of_pos P hP (Y ∪ Z) a hp)
      have hZ := ne_of_gt (marg_pos_of_pos P hP Z a hp)
      have hU := ne_of_gt (marg_pos_of_pos P hP (R ∪ Y ∪ Z) a hp)
      rw [Real.logb_div (mul_ne_zero hU hZ) (mul_ne_zero hR hY),
        Real.logb_mul hU hZ, Real.logb_mul hR hY]
      ring
  rw [hsum]
  ring

end P2M09d109JakulinThree
open JakulinBratko P2M09d109JakulinThree


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (A B D : ι) (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D) :
    I P {A, B, D} = cmiSum P {A} {B} {D} - miSum P {A} {B} ∧
    I P {A, B, D} = miSum P {A, B} {D} - miSum P {A} {D} - miSum P {B} {D} ∧
    I P {A, B, D} = H P {A, B} + H P {B, D} + H P {A, D}
        - H P {A} - H P {B} - H P {D} - H P {A, B, D} ∧
    cmiSum P {A} {B} {D} - miSum P {A} {B} =
      cmiSum P {A} {D} {B} - miSum P {A} {D} ∧
    cmiSum P {A} {B} {D} - miSum P {A} {B} =
      cmiSum P {D} {B} {A} - miSum P {D} {B}  := by
  classical
  have hpow : ({D} : Finset ι).powerset = {∅, {D}} := by
    ext T
    simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  have hI : I P {A, B, D} = H P {A, B} + H P {B, D} + H P {A, D}
      - H P {A} - H P {B} - H P {D} - H P {A, B, D} := by
    simp [I, Finset.sum_powerset_insert, hpow, hAB, hAD, hBD,
      Ne.symm hAB, Ne.symm hAD, Ne.symm hBD, H_empty P hP]
    <;> ring
  simp_rw [mi_entropy P hP, cmi_entropy P hP]
  simp only [Finset.singleton_union, Finset.union_singleton,
    Finset.insert_union, Finset.union_insert, Finset.union_empty]
  simp only [Finset.insert_comm, Finset.pair_comm] at hI ⊢
  have hperm : ({B, D, A} : Finset ι) = {A, D, B} := by
    ext i
    simp [or_comm, or_left_comm, or_assoc]
  simp only [hperm]
  exact ⟨by linarith, by linarith, hI, by ring, by ring⟩

#print axioms solution
