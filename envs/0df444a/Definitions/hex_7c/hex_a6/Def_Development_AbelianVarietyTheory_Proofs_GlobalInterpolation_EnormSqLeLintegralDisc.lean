-- Prove2me | Definitions.hex_7c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EnormSqLeLintegralDisc
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EnormSqLeLintegralDisc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:46.919799+00:00
-- url     : https://prove2.me/theorems/7ca647a6-1986-43cb-919d-c3598b78cfa4
-- title:
--   Enorm Sq Le Lintegral Disc
-- statement:
--   Definitions and structural lemmas for Enorm Sq Le Lintegral Disc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EnormSqLeLintegralDisc.lean

import Mathlib
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EnormPowLeInvMeasureMulLintegralBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
namespace GlobalTheory
noncomputable def euclideanLineIsometry : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℝ] ℂ where
  toFun z := z 0
  invFun w := WithLp.toLp 2 (fun _ => w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  norm_map' z := by
    show ‖z 0‖ = ‖z‖
    rw [EuclideanSpace.norm_eq]
    simp
end GlobalTheory


