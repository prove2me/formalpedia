-- Prove2me | Definitions.hex_83.hex_ed.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TwistSatHolds
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TwistSatHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:25:30.262507+00:00
-- url     : https://prove2.me/theorems/83eda338-92b3-58fe-ad8c-ae499a36a736
-- title:
--   Twist Sat Holds
-- statement:
--   Definitions and structural lemmas for Twist Sat Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/TwistSatHolds.lean

import Definitions.hex_29.hex_7b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CTZeroCut
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun Formalism.UG GlobalTheory.PRep
namespace DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end DiscreteGroups.T1.G
end


