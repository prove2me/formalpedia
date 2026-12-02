-- Prove2me | solution 1 for JakulinBratko.eq6_total_correlation_three
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:29:39.646647+00:00
-- url     : https://prove2.me/submissions/277cbfd3-c3c9-4821-b7bf-fd6659ea3885

import Definitions.hex_a0.hex_cc.Def_JakulinBratko_IsLaw
import Definitions.hex_29.hex_f2.Def_JakulinBratko_I
import Definitions.hex_61.hex_19.Def_JakulinBratko_C
import Definitions.hex_92.hex_eb.Def_JakulinBratko_attrMarg
import Definitions.hex_bd.hex_6c.Def_JakulinBratko_miSum
import Theorems.hex_5b.hex_89.Thm_JakulinBratko_totalCorrelation_decomposition

set_option autoImplicit false

namespace P2M09d109JakulinTotal
open JakulinBratko
open scoped BigOperators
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


end P2M09d109JakulinTotal
open JakulinBratko P2M09d109JakulinTotal


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (A B D : ι) (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D) :
    C P {A, B, D} = miSum P {A} {B} + miSum P {B} {D} + miSum P {A} {D} + I P {A, B, D} ∧
    0 ≤ C P {A, B, D} ∧
    (C P {A, B, D} = 0 ↔ ∀ s : (∀ i : ↥({A, B, D} : Finset ι), α i),
      marg P {A, B, D} s =
        attrMarg P A (s ⟨A, by simp⟩) * attrMarg P B (s ⟨B, by simp⟩) *
          attrMarg P D (s ⟨D, by simp⟩))  := by
  classical
  have hpow : ({D} : Finset ι).powerset = {∅, {D}} := by
    ext T
    simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  have hI : I P {A, B, D} = H P {A, B} + H P {B, D} + H P {A, D}
      - H P {A} - H P {B} - H P {D} - H P {A, B, D} := by
    simp [I, Finset.sum_powerset_insert, hpow, hAB, hAD, hBD,
      Ne.symm hAB, Ne.symm hAD, Ne.symm hBD, P2M09d109JakulinTotal.H_empty P hP]
    <;> ring
  have hmain := JakulinBratko.totalCorrelation_decomposition P hP {A, B, D}
  refine ⟨?_, hmain.2.2.1, ?_⟩
  · rw [hI, mi_entropy P hP, mi_entropy P hP, mi_entropy P hP]
    simp [C, hAB, hAD, hBD, Ne.symm hAB, Ne.symm hAD, Ne.symm hBD,
      Finset.singleton_union, Finset.union_singleton, Finset.pair_comm]
    <;> ring
  · have hprod : ∀ s : (∀ i : ↥({A, B, D} : Finset ι), α i),
        (∏ X : ↥({A, B, D} : Finset ι), attrMarg P X (s X)) =
          attrMarg P A (s ⟨A, by simp⟩) * attrMarg P B (s ⟨B, by simp⟩) *
            attrMarg P D (s ⟨D, by simp⟩) := by
      intro s
      have hu : (Finset.univ : Finset ↥({A, B, D} : Finset ι)) =
          {⟨A, by simp⟩, ⟨B, by simp⟩, ⟨D, by simp⟩} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, true_iff]
        simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
      rw [hu]
      simp [hAB, hAD, hBD, Subtype.ext_iff, mul_assoc]
    simpa only [hprod] using hmain.2.2.2

#print axioms solution
