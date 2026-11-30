-- Prove2me | solution 1 for RamanujanNested.targetRadical_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:58:46.468962+00:00
-- url     : https://prove2.me/submissions/6f33dae6-a4a2-4761-93b5-e681c6316a6e

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Theorems.hex_c4.hex_73.Thm_RamanujanNested_rStar_targetCoeff
public import Theorems.hex_2b.hex_58.Thm_RamanujanNested_targetCoeff_nonneg
public import Theorems.hex_bc.hex_c0.Thm_RamanujanNested_rollUp_bounded


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) (d : ℕ) :
    0 ≤ rollUp (fun _ => targetCoeff t) T d ∧ rollUp (fun _ => targetCoeff t) T d ≤ t := by
  have hA : 0 ≤ targetCoeff t := targetCoeff_nonneg ht
  have hStar : rStar (targetCoeff t) = t := rStar_targetCoeff ht
  have hTA : T ≤ rStar (targetCoeff t) := by rw [hStar]; exact hTt
  have := rollUp_bounded hA hT0 hTA d (fun _ => targetCoeff t) (fun _ => le_refl _)
  rwa [hStar] at this
end RamanujanNested
