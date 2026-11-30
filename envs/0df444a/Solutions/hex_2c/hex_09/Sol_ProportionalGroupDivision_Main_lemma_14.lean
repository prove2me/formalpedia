-- Prove2me | solution 1 for ProportionalGroupDivision.Main.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:13.430757+00:00
-- url     : https://prove2.me/submissions/103b3483-b015-4b96-b6e7-568311776e33

import Mathlib
import Definitions.hex_54.hex_ae.Def_ProportionalGroupDivision_Main_Discrepancy

open scoped BigOperators ENNReal

namespace ProportionalGroupDivision.Main

theorem l14_aux (k : ℕ) (hk : 2 ≤ k) (n : Fin k → ℕ) (hpos : ∀ i, 0 < n i) :
    ENNReal.ofReal (((k : ℝ) - 1) / k) ≤ discOne n := by
  have hm : 0 < k - 1 := by omega
  let A : GroupMatrices n (k - 1) := fun _ _ _ => 1
  have hA : IsUnitEntries A := fun _ _ _ => ⟨zero_le_one, le_rfl⟩
  have key : ENNReal.ofReal (((k : ℝ) - 1) / k) ≤ instanceDisc A := by
    refine le_iInf fun σ => ?_
    have hns : ¬ Function.Surjective σ := by
      intro hs
      have := Fintype.card_le_of_surjective σ hs
      simp at this; omega
    simp only [Function.Surjective, not_forall] at hns
    obtain ⟨i, hi⟩ := hns
    simp only [not_exists] at hi
    have hb : bundle σ i = ∅ := by
      ext g; simp [bundle, hi g]
    refine le_trans ?_ (le_iSup₂ (f := fun (i : Fin k) (j : Fin (n i)) =>
      ENNReal.ofReal (rowShare A i j - rowGain A σ i j)) i ⟨0, hpos i⟩)
    apply ENNReal.ofReal_le_ofReal
    simp only [rowShare, rowGain, hb, Finset.sum_empty, sub_zero, A]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega)]; simp
  refine le_trans key ?_
  exact le_trans (le_iSup₂ (f := fun (A : GroupMatrices n (k-1)) (_ : IsUnitEntries A) => instanceDisc A) A hA)
    (le_iSup₂ (f := fun (m : ℕ) (_ : 0 < m) => ⨆ (A : GroupMatrices n m) (_ : IsUnitEntries A), instanceDisc A) (k-1) hm)

end ProportionalGroupDivision.Main

open ProportionalGroupDivision.Main in
theorem solution (k : ℕ) (hk : 2 ≤ k) (n : Fin k → ℕ) (_hmono : Antitone n)
    (hpos : ∀ i, 0 < n i) :
    ENNReal.ofReal (((k : ℝ) - 1) / k) ≤ discOne n := l14_aux k hk n hpos
