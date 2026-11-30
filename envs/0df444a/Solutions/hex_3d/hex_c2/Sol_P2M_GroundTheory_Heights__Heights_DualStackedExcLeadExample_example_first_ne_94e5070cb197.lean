-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_example_first_ne_94e5070cb197
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:42:35.422192+00:00
-- url     : https://prove2.me/submissions/e8c4e68f-b334-4ed2-9654-1cb80c8bce6e

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Theorems.hex_16.hex_68.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_first_605def9e0c1e
import Theorems.hex_25.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcResidueExample_halfBasis_apply_2282c4c66640


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcLeadExample
namespace GroundTheory.Heights₂.Heights.DualStackedExcLeadExample
theorem _root_.solution :
    stackedFormEval dualBasisStandard DualStackedExcResidueExample.halfBasis (graphFirst ()) ≠ 0 := by
  rw [stackedFormEval_first, DualStackedExcResidueExample.halfBasis_apply]
  intro h
  have h2 := congrArg (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) h
  simp [DualStackedExcResidueExample.halfDual] at h2
end GroundTheory.Heights₂.Heights.DualStackedExcLeadExample
