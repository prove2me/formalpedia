-- Prove2me | Definitions.hex_1c.hex_99.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_RealLowOf
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_RealLowOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T19:13:02.576118+00:00
-- url     : https://prove2.me/theorems/1c99c8bf-bab2-5b49-968c-7953cbcd7121
-- title:
--   Real Low Of
-- statement:
--   Definitions and structural lemmas for Real Low Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/RealLowOf.lean

import Definitions.hex_ac.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_CpowProdOfReal
import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end PositivityTheory.SiegelWeilFormula.GReal


