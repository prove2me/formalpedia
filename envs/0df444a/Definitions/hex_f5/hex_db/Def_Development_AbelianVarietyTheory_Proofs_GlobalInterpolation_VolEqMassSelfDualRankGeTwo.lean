-- Prove2me | Definitions.hex_f5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolEqMassSelfDualRankGeTwo
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolEqMassSelfDualRankGeTwo
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:09:28.898895+00:00
-- url     : https://prove2.me/theorems/f5db1d8c-36af-5154-9643-f82fd7ca782c
-- title:
--   Vol Eq Mass Self Dual Rank Ge Two
-- statement:
--   Definitions and structural lemmas for Vol Eq Mass Self Dual Rank Ge Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolEqMassSelfDualRankGeTwo.lean

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHermitianSpaceSelfDualLatticeSignatureStatement
import Definitions.hex_e0.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatioUpPositiveLineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Glob
end GlobalTheory.Glob


