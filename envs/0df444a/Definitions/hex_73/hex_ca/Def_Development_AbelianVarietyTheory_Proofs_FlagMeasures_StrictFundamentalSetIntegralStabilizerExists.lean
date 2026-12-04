-- Prove2me | Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetIntegralStabilizerExists
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetIntegralStabilizerExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:10:59.654556+00:00
-- url     : https://prove2.me/theorems/73caa9af-a1b2-5cee-a640-132055e0e17d
-- title:
--   Strict Fundamental Set Integral Stabilizer Exists
-- statement:
--   Definitions and structural lemmas for Strict Fundamental Set Integral Stabilizer Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalSetIntegralStabilizerExists.lean

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm


