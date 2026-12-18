-- Prove2me | solution 1 for RobustTrust.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:06:17.393361+00:00
-- url     : https://prove2.me/submissions/860b25c2-a846-4e73-a6fb-f5ea6b012c48

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace L5
open RobustTrust

lemma k_pos {n k : ℕ} (hn : 0 < n) (Pm : Matrix (Fin n) (Fin k) ℝ)
    (hP : IsRowStochastic Pm) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · have := hP.2 ⟨0, hn⟩; simp at this
  · exact h

/-- The constant matrix all of whose rows are `e₀`. -/
lemma const_rows {n k : ℕ} (hk : 0 < k) (Pm : Matrix (Fin n) (Fin k) ℝ)
    (hP : IsRowStochastic Pm) :
    RowsEqual (Pm * Matrix.of (fun (_ : Fin k) (j : Fin k) => if j = ⟨0, hk⟩ then (1:ℝ) else 0)) := by
  intro i i'
  funext j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hP.2 i, hP.2 i']

lemma lam_le_one {k : ℕ} (α : ℝ) (G : Matrix (Fin k) (Fin k) ℝ)
    (hG : ∀ i j, α * (1 : Matrix (Fin k) (Fin k) ℝ) i j ≤ G i j) (hs : ∀ i, ∑ j, G i j = 1)
    (i : Fin k) : α ≤ 1 := by
  have hoff : ∀ j, j ≠ i → 0 ≤ G i j := by
    intro j hj; have := hG i j; simpa [Matrix.one_apply, Ne.symm hj] using this
  have hii : α ≤ G i i := by have := hG i i; simpa [Matrix.one_apply] using this
  have : G i i ≤ ∑ j, G i j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : 0 ≤ ∑ j ∈ Finset.univ.erase i, G i j :=
      Finset.sum_nonneg (fun j hj => hoff j (Finset.ne_of_mem_erase hj))
    linarith
  linarith [hs i]

theorem main' {n k : ℕ} (hn : 0 < n) (Pm : Matrix (Fin n) (Fin k) ℝ)
    (hP : IsRowStochastic Pm) : mvaMat Pm = lambdaLP Pm := by
  have hk := k_pos hn Pm hP
  set S := {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ B : Matrix (Fin k) (Fin k) ℝ, IsRowStochastic B ∧ RowsEqual (Pm * garbling α B)} with hS
  set L := {α : ℝ | ∃ G : Matrix (Fin k) (Fin k) ℝ,
    (∀ i j, α * (1 : Matrix (Fin k) (Fin k) ℝ) i j ≤ G i j) ∧ (∀ i, ∑ j, G i j = 1) ∧
      RowsEqual (Pm * G)} with hL
  have hmva : mvaMat Pm = sSup S := rfl
  have hlam : lambdaLP Pm = sSup L := rfl
  set E : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of (fun (_ : Fin k) (j : Fin k) => if j = ⟨0, hk⟩ then (1:ℝ) else 0) with hE
  have hEs : IsRowStochastic E := by
    refine ⟨fun i j => by simp only [hE, Matrix.of_apply]; split_ifs <;> norm_num, fun i => ?_⟩
    simp [hE]
  have h0S : (0:ℝ) ∈ S := by
    refine ⟨⟨le_refl _, zero_le_one⟩, E, hEs, ?_⟩
    have : garbling 0 E = E := by simp [garbling]
    rw [this]; exact const_rows hk Pm hP
  have hSb : BddAbove S := ⟨1, fun a ha => ha.1.2⟩
  have hLb : BddAbove L := ⟨1, fun a ⟨G, hG, hs, _⟩ => lam_le_one a G hG hs ⟨0, hk⟩⟩
  have hSL : S ⊆ L := by
    rintro a ⟨⟨ha0, ha1⟩, B, hB, hrows⟩
    refine ⟨garbling a B, fun i j => ?_, fun i => ?_, hrows⟩
    · simp only [garbling, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have := hB.1 i j
      nlinarith
    · simp only [garbling, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hB.2 i, Matrix.one_apply]
      simp
  have hLS : ∀ a ∈ L, a ≤ sSup S := by
    rintro a ⟨G, hG, hs, hrows⟩
    rcases le_or_gt a 0 with ha | ha
    · exact le_trans ha (le_csSup hSb h0S)
    have ha1 : a ≤ 1 := lam_le_one a G hG hs ⟨0, hk⟩
    apply le_csSup hSb
    rcases eq_or_lt_of_le ha1 with rfl | ha1'
    · -- G = 1
      have hG1 : G = 1 := by
        funext i j
        have hoff : ∀ j, j ≠ i → 0 ≤ G i j := by
          intro j hj; have := hG i j; simpa [Matrix.one_apply, Ne.symm hj] using this
        have hii : 1 ≤ G i i := by have := hG i i; simpa [Matrix.one_apply] using this
        have hsum := hs i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have hz : ∑ j ∈ Finset.univ.erase i, G i j = 0 := by
          have : 0 ≤ ∑ j ∈ Finset.univ.erase i, G i j :=
            Finset.sum_nonneg (fun j hj => hoff j (Finset.ne_of_mem_erase hj))
          linarith
        have hz' := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => hoff j (Finset.ne_of_mem_erase hj))).1 hz
        by_cases hij : j = i
        · subst hij; simp [Matrix.one_apply]; linarith
        · rw [hz' j (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)]
          simp [Matrix.one_apply, Ne.symm hij]
      refine ⟨⟨zero_le_one, le_refl _⟩, 1, ⟨fun i j => ?_, fun i => ?_⟩, ?_⟩
      · simp only [Matrix.one_apply]; split_ifs <;> norm_num
      · simp [Matrix.one_apply]
      · have : garbling 1 (1 : Matrix (Fin k) (Fin k) ℝ) = G := by rw [hG1]; simp [garbling]
        rw [this]; exact hrows
    · set B : Matrix (Fin k) (Fin k) ℝ := (1 - a)⁻¹ • (G - a • 1) with hB
      have h1a : 0 < 1 - a := by linarith
      have hgB : garbling a B = G := by
        simp only [garbling, hB, smul_smul, mul_inv_cancel₀ h1a.ne', one_smul]
        abel
      refine ⟨⟨ha.le, ha1⟩, B, ⟨fun i j => ?_, fun i => ?_⟩, by rw [hgB]; exact hrows⟩
      · simp only [hB, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        have := hG i j
        exact mul_nonneg (inv_nonneg.2 h1a.le) (by linarith)
      · simp only [hB, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hs i]
        simp [Matrix.one_apply]
        field_simp
  rw [hmva, hlam]
  apply le_antisymm
  · exact csSup_le_csSup hLb ⟨0, h0S⟩ hSL
  · exact csSup_le ⟨0, hSL h0S⟩ hLS

end L5

theorem solution {n k : ℕ} (hn : 0 < n) (Pm : Matrix (Fin n) (Fin k) ℝ)
    (hP : RobustTrust.IsRowStochastic Pm) : RobustTrust.mvaMat Pm = RobustTrust.lambdaLP Pm :=
  L5.main' hn Pm hP
