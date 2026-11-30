-- Prove2me | Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SummableOfSupport
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SummableOfSupport
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:09:55.81082+00:00
-- url     : https://prove2.me/theorems/d79ad8a1-84ca-4572-a9ca-0ed0a5128694
-- title:
--   Summable Of Support
-- statement:
--   Definitions and structural lemmas for Summable Of Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SummableOfSupport.lean

import Mathlib
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ce.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermsLatticeBound
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_AutomorphicBallCount
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutBallCount
import Definitions.hex_e0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDyadicShellIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset Formalism.MainNotions.S GlobalTheory.Count
namespace GlobalTheory.FarTerms
end GlobalTheory.FarTerms


