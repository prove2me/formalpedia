-- Prove2me | solution 1 for NestedLogitAssort.PartialCapture.K_le_Khat
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:54:03.432151+00:00
-- url     : https://prove2.me/submissions/0bc5cf11-0db0-41e7-a75f-d10c8f6e4b06

import Mathlib
import Definitions.hex_db.hex_f0.Def_NestedLogitAssort_PartialCapture_K
import Definitions.hex_fb.hex_0b.Def_NestedLogitAssort_PartialCapture_Khat
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section



open NestedLogitAssort.PartialCapture

theorem solution {M : Type*} [Fintype M] {n : ℕ}
    (I : Instance M n)
    (hv0 : 0 ≤ I.v0) (hw0 : ∀ i, 0 ≤ I.w0 i) (hv : ∀ i j, 0 ≤ I.v i j)
    (hr : ∀ i j, 0 ≤ I.r i j) (hanti : ∀ i, Antitone (I.r i))
    (hγ0 : ∀ i, 0 ≤ I.γ i) (hγ1 : ∀ i, I.γ i ≤ 1)
    (i : M) (ε : ℝ) (hε : 0 ≤ ε) :
    K I i ε ≤ Khat I i ε := by
  classical
  have hs : {s : ℝ | ∃ S : Finset (Fin n), ∑ j ∈ S, I.v i j ≤ ε ∧
      s = ∑ j ∈ S, I.r i j * I.v i j}.Nonempty :=
    ⟨0, ∅, by simpa using hε, by simp⟩
  have hb : BddAbove {s : ℝ | ∃ z : Fin n → ℝ, Feas11 I i ε z ∧
      s = ∑ j, I.r i j * I.v i j * z j} := by
    refine ⟨∑ j, I.r i j * I.v i j, ?_⟩
    rintro a ⟨z, hz, rfl⟩
    apply Finset.sum_le_sum
    intro j _
    have hj : z j ≤ 1 := (hz.2 j).2.trans (by split_ifs <;> norm_num)
    exact mul_le_of_le_one_right (mul_nonneg (hr i j) (hv i j)) hj
  unfold K Khat
  apply csSup_le hs
  rintro a ⟨S, hS, rfl⟩
  let z : Fin n → ℝ := fun j => if j ∈ S then 1 else 0
  have heq (f : Fin n → ℝ) : ∑ j, f j * z j = ∑ j ∈ S, f j := by
    simp [z]
  have hz : Feas11 I i ε z := by
    constructor
    · simpa only [heq] using hS
    · intro j
      by_cases hj : j ∈ S
      · have hle : I.v i j ≤ ε :=
          (Finset.single_le_sum (fun j _ => hv i j) hj).trans hS
        simp [z, hj, hle]
      · simp only [z, if_neg hj, le_refl, true_and]
        split_ifs <;> norm_num
  exact le_csSup hb ⟨z, hz, (heq (fun j => I.r i j * I.v i j)).symm⟩
