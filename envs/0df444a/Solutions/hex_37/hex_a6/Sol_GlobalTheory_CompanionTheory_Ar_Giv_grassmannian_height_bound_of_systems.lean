-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.grassmannian_height_bound_of_systems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:28:36.074013+00:00
-- url     : https://prove2.me/submissions/6ed69433-fd65-41d9-9aa0-227ef821ea6f

import Mathlib
import Definitions.hex_5f.hex_68.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_InputsOfUse
import Definitions.hex_74.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GrassmannHeightZ2OfStatements
import Definitions.hex_b6.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_GrassmannianHeightBoundOfSystems
import Theorems.hex_d4.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Giv_hsLinks_of_use
import Theorems.hex_e0.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Giv_inputs_of_use
import Theorems.hex_91.hex_76.Thm_GlobalTheory_T_grassmann_height_Z2_of_inputs_and_Z2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse →
      ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement →
        GroundTheory.Heights₂.Heights.LowerBoundFree.GrassmannianHeightZTwo.Statement := by
  intro hSys hU hBig hResK
  exact GlobalTheory.T.grassmann_height_Z2_of_inputs_and_Z2 (inputs_of_use hSys hU hBig hResK) hSys
    (hsLinks_of_use hU hBig).2.2.1
end GlobalTheory.CompanionTheory.Ar.Giv
