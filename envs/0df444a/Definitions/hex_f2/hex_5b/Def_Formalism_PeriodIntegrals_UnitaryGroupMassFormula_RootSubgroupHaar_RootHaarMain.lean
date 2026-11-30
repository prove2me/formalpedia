-- Prove2me | Definitions.hex_f2.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_RootHaarMain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_RootHaarMain
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:01:04.947186+00:00
-- url     : https://prove2.me/theorems/f25bcff3-9ef7-509c-9222-ce865a5b8165
-- title:
--   Root Haar Main
-- statement:
--   Definitions and structural lemmas for Root Haar Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/RootHaarMain.lean

import Definitions.hex_2c.hex_72.Def_Formalism_PeriodIntegrals_AmpRootH
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
end PI.AmpRootHaarW


