-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Link.provHS_of_use
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:03:07.459479+00:00
-- url     : https://prove2.me/submissions/1bc9a53d-0d3f-4b6f-a29b-0cd73ad38005

import Mathlib
import Definitions.hex_8c.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_HsLinksOfUse
import Definitions.hex_04.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_SelfIntersectionLeOfBoundedInjectionUse
import Definitions.hex_bd.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_ArithmeticHilbertSamuelOfSystems
import Definitions.hex_fa.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_SmallSectionsUpperOfUse
import Definitions.hex_c0.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeIndexOfIntersection
import Definitions.hex_ab.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_ProvHSOfUse
import Theorems.hex_5c.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Giv_arithmetic_hilbert_samuel_of_systems
import Theorems.hex_d4.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Giv_hsLinks_of_use
import Theorems.hex_38.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Giv_selfIntersection_le_of_boundedInjection_use
import Theorems.hex_29.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Giv_smallSections_upper_of_use
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_T_big_line_implies_height_positivity
import Theorems.hex_fe.hex_13.Thm_PositivityTheory_MbHsUse_HSUse_g7p
import Theorems.hex_50.hex_8c.Thm_PositivityTheory_MbHsUse_HSUse_z1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Link
namespace GlobalTheory.CompanionTheory.Ar.Link
theorem _root_.solution :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse →
      ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → Prov.HS := by
  intro hI hU hBig hRes
  obtain ⟨g1, z1, z2, g6p, -, -⟩ := GlobalTheory.CompanionTheory.Ar.Giv.hsLinks_of_use hU hBig
  exact ⟨z1, z2, g1, g6p, GlobalTheory.T.big_line_implies_height_positivity hBig, hU.g7p, GlobalTheory.CompanionTheory.Ar.Giv.smallSections_upper_of_use hI hU hRes,
    GlobalTheory.CompanionTheory.Ar.Giv.selfIntersection_le_of_boundedInjection_use hU hBig,
    GlobalTheory.CompanionTheory.Ar.Giv.arithmetic_hilbert_samuel_of_systems hI hU hBig hRes⟩
end GlobalTheory.CompanionTheory.Ar.Link
