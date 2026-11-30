-- Prove2me | Definitions.hex_64.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUpdateSubShear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUpdateSubShear
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-25T01:37:15.291143+00:00
-- url     : https://prove2.me/theorems/64f4c884-d763-4080-85c5-fe9e86158f57
-- title:
--   Lintegral Update Sub Shear
-- statement:
--   Definitions and structural lemmas for Lintegral Update Sub Shear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralUpdateSubShear.lean

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD MeasureTheory GlobalTheory.IntBall
open scoped ENNReal Matrix
namespace GlobalTheory
end GlobalTheory


