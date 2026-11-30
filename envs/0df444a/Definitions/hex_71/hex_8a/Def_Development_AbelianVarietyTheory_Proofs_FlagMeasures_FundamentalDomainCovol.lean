-- Prove2me | Definitions.hex_71.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainCovol
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainCovol
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:42:07.909631+00:00
-- url     : https://prove2.me/theorems/718a453c-6a09-59a8-9a8f-a524b3547a93
-- title:
--   Fundamental Domain Covol
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Covol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FundamentalDomainCovol.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_66.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundamentalDomainSmulIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
namespace GlobalTheory.ClosedSubgroupCovol
end GlobalTheory.ClosedSubgroupCovol


