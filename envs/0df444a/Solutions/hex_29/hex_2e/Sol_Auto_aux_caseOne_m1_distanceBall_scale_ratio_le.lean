-- Prove2me | solution 1 for Auto.aux_caseOne_m1_distanceBall_scale_ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:07:31.880256+00:00
-- url     : https://prove2.me/submissions/7eff7776-e83f-4725-8282-8b72fab450c7

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {a b : ℤ → ℝ}
    (ha : SpacedSequence a) {d : ℕ} (hb : b ∈ sequenceDistanceBall a (d : WithTop ℕ))
    (h j : ℤ) :
    b j / ((2 : ℝ) ^ h * a (j + (d : ℤ))) ≤ (2 : ℝ) ^ (-h) := by
  rcases hb with ⟨_, hdist⟩
  have hwithin : WithinSequenceDistance a b d :=
    aux_withinSequenceDistance_of_sequenceDistance_le ha hdist
  have hbj : b j ≤ a (j + (d : ℤ)) := by
    simpa using (hwithin j).2
  have hden : 0 < (2 : ℝ) ^ h * a (j + (d : ℤ)) :=
    mul_pos (zpow_pos (by norm_num) _) (ha _).1
  apply (div_le_iff₀ hden).2
  calc
    b j ≤ a (j + (d : ℤ)) := hbj
    _ = ((2 : ℝ) ^ (-h) * (2 : ℝ) ^ h) * a (j + (d : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul]
    _ = (2 : ℝ) ^ (-h) * ((2 : ℝ) ^ h * a (j + (d : ℤ))) := by ring
end Auto
