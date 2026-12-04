-- Prove2me | solution 1 for GlobalTheory.CuspGeo.shortCusp_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:28.655482+00:00
-- url     : https://prove2.me/submissions/3d58737b-a135-4706-a6a3-2ab68cf6ecf5

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_39.hex_29.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_AutomorphicFormsFiniteDimensional
import Definitions.hex_40.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShortVectorCuspUnipotentCoverAllInstances
import Theorems.hex_2c.hex_7f.Thm_GlobalTheory_CuspGeo_shortCusp_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
open GlobalTheory GlobalTheory.CuspGeo
namespace GlobalTheory.CuspGeo
theorem _root_.solution : ∀ I : AutInst, ShortCusp I := shortCusp_holds
end GlobalTheory.CuspGeo
