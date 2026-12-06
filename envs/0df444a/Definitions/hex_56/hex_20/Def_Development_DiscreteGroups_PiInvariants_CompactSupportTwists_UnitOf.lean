-- Prove2me | Definitions.hex_56.hex_20.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UnitOf
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UnitOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:15:40.45597+00:00
-- url     : https://prove2.me/theorems/56200fb8-4485-5f54-898d-18ac69a330a3
-- title:
--   Unit Of
-- statement:
--   Definitions and structural lemmas for Unit Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/UnitOf.lean

import Mathlib
import Definitions.hex_98.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_DescentOfLocalGlobalInputs
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
namespace DiscreteGroups.T1.Desc
section Ideles
variable {E : Type} [Field E] [NumberField E]
end Ideles
end DiscreteGroups.T1.Desc
end


