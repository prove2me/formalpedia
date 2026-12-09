-- Prove2me | Definitions.hex_d3.hex_a8.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_DomOneMeasure
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_DomOneMeasure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T00:17:05.225454+00:00
-- url     : https://prove2.me/theorems/d3a85fbb-9a36-552e-a9e3-5a66f45c2597
-- title:
--   Dom One Measure
-- statement:
--   Definitions and structural lemmas for Dom One Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/DomOneMeasure.lean

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
namespace DiscreteGroups.T1.G
end DiscreteGroups.T1.G
end


