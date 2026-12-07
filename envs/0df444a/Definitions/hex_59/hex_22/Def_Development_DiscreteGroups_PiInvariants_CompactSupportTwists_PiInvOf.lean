-- Prove2me | Definitions.hex_59.hex_22.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvOf
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:37:12.504484+00:00
-- url     : https://prove2.me/theorems/59225a19-324a-53b7-8c91-7c057c8e620a
-- title:
--   Pi Inv Of
-- statement:
--   Definitions and structural lemmas for Pi Inv Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiInvOf.lean

import Definitions.hex_b7.hex_9e.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PairZero
import Definitions.hex_d3.hex_67.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosSt
import Definitions.hex_48.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelRowsColumnsSquareIntegrable
import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal InnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace DiscreteGroups.T1.G
attribute [local instance] borelH
end DiscreteGroups.T1.G
end


