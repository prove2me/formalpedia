-- Prove2me | solution 1 for GlobalTheory.T.discrete_spectrum_of_residual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:11:52.289273+00:00
-- url     : https://prove2.me/submissions/e738ea65-b130-48a3-b40a-b98ff773554f

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidualStatement
import Theorems.hex_77.hex_84.Thm_GlobalTheory_SpehInfChar_discreteSpectrumGL_of_residual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.DiscreteSpectrumResidual → GlobalTheory.Published.DiscreteSpectrumGL := by
  first | exact @GlobalTheory.SpehInfChar.discreteSpectrumGL_of_residual | exact GlobalTheory.SpehInfChar.discreteSpectrumGL_of_residual | (intros; apply GlobalTheory.SpehInfChar.discreteSpectrumGL_of_residual <;> assumption)
