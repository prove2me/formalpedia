-- Prove2me | solution 2 for CompanionTheory.D.Upq.Sm.smooth_cyclic_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:04.401481+00:00
-- url     : https://prove2.me/submissions/1e4c18df-b826-4c16-ab9f-a9fe8dffe01d

import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_60.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyclicVectors
import Theorems.hex_73.hex_f9.Thm_CompanionTheory_D_Upq_Sm_smoothCyc_of_kFinSmooth
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
namespace CompanionTheory.D.Upq.Sm
theorem _root_.solution : PI.SmoothCyc := smoothCyc_of_kFinSmooth CompanionTheory.D.gk.admitted.k_finite_smooth
end CompanionTheory.D.Upq.Sm
