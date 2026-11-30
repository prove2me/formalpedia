-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.smc_cpart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:15:40.834872+00:00
-- url     : https://prove2.me/submissions/650ac4dd-fd7c-4e5a-b51f-83d6de537304

import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_3a.hex_13.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LieOperatorConjHolds
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (Z : Matrix (Fin n) (Fin n) ℂ) :
    inG ε (S7.cpart1 ε Z) ∧ inG ε (S7.cpart2 ε Z) ∧ Z = S7.cpart1 ε Z + Complex.I • S7.cpart2 ε Z ∧
      (inG ε Z → S7.cpart1 ε Z = Z ∧ S7.cpart2 ε Z = 0) :=
  Formalism.REAL.complex_parts_mem_lie_algebra_holds n ε Z
end ReciprocityTheory.ChartRestriction.DS
