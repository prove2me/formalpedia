-- Prove2me | Definitions.hex_d2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormConstSec
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormConstSec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:24:57.706242+00:00
-- url     : https://prove2.me/theorems/d232fff0-5e6a-5cf3-a82a-4b9e044b307c
-- title:
--   Norm Const Sec
-- statement:
--   Definitions and structural lemmas for Norm Const Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormConstSec.lean

import Mathlib
import Definitions.hex_41.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsZpowMulIsUnitOfMem
import Definitions.hex_0c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValUnitNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH GlobalTheory.ZH.FrameNorm
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.ZH.FrameNorm
open CrdCalc
end GlobalTheory.ZH.FrameNorm
end


