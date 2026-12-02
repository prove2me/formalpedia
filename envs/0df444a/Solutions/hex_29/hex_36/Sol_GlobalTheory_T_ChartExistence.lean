-- Prove2me | solution 1 for GlobalTheory.T.ChartExistence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:35:51.995425+00:00
-- url     : https://prove2.me/submissions/6c3b9729-39df-4fbb-9815-7b0fba1b3d67

import Mathlib
import Definitions.hex_48.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ChartExistence
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_02.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ChartExistenceStatement
import Theorems.hex_c7.hex_ef.Thm_GlobalTheory_CompanionTheory_ProdExChart_chartExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Bmu
set_option maxHeartbeats 1000000
theorem solution : ChartExists := by
  first
  | exact GlobalTheory.CompanionTheory.ProdExChart.chartExists
  | (intros; exact GlobalTheory.CompanionTheory.ProdExChart.chartExists)
  | (apply GlobalTheory.CompanionTheory.ProdExChart.chartExists <;> first | assumption | infer_instance)
