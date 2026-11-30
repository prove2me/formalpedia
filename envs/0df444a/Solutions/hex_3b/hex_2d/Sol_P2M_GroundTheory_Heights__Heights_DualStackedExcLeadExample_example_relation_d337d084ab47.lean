-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_example_relation_d337d084ab47
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:42:13.838206+00:00
-- url     : https://prove2.me/submissions/2fdcdd93-0553-4a90-bae1-9775893a6d2a

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Theorems.hex_16.hex_68.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_first_605def9e0c1e
import Theorems.hex_88.hex_27.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_second_0874477a6bad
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
    stackedFormEval dualBasisStandard DualStackedExcResidueExample.halfBasis
      (graphSecond () - C 2 * graphFirst ()) = 0 := by
  rw [map_sub, map_mul, stackedFormEval_first, stackedFormEval_second, dualBasisStandard_apply,
    DualStackedExcResidueExample.halfBasis_apply]
  simp only [stackedFormEval, oneDual, DualStackedExcResidueExample.halfDual]
  simp
  rw [← mul_assoc, ← map_ofNat C 2, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1, one_mul, sub_self]
end GroundTheory.Heights₂.Heights.DualStackedExcLeadExample
