-- Prove2me | solution 1 for RamanujanNested.oscillatory_controlled_negative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:49.3581+00:00
-- url     : https://prove2.me/submissions/b710c9cb-5ae5-4188-ba16-fb1e2129116c

module
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
public import Theorems.hex_93.hex_26.Thm_RamanujanNested_oscillatory_bounds
public import Theorems.hex_8e.hex_26.Thm_RamanujanNested_rollUp_controlled_negative


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {α : ℝ} (hα : 0 ≤ α)
    (hadm : α ≤ 1 / rStar (1 + α)) (T : ℝ) (hT0 : 0 ≤ T) (hTA : T ≤ rStar (1 + α)) :
    ∀ d, (0 ≤ rollUp (oscillatoryCoeff α) T d ∧
            rollUp (oscillatoryCoeff α) T d ≤ rStar (1 + α)) ∧
          (0 ≤ 1 + oscillatoryCoeff α 1 *
                rollUp (fun k => oscillatoryCoeff α (k + 1)) T d) := by
  intro d
  have hA : (0 : ℝ) ≤ 1 + α := by linarith
  have ha_lo : ∀ k, -α ≤ oscillatoryCoeff α k := fun k => by
    have := (oscillatory_bounds hα k).1; linarith
  have ha_le : ∀ k, oscillatoryCoeff α k ≤ 1 + α := fun k => (oscillatory_bounds hα k).2
  exact rollUp_controlled_negative hA hα hadm hT0 hTA d (oscillatoryCoeff α) ha_lo ha_le
end RamanujanNested
