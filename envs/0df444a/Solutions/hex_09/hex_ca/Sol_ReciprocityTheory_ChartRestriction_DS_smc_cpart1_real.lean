-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.smc_cpart1_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:17:13.364114+00:00
-- url     : https://prove2.me/submissions/2215a3be-9953-447e-80f1-79cc2aa8d131

import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_3a.hex_13.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LieOperatorConjHolds
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Theorems.hex_76.hex_bb.Thm_Formalism_REAL_p0auxiliary_cpart1_real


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
theorem _root_.solution (x : ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    S7.cpart1 ε ((x : ℂ) • Z) = (x : ℂ) • S7.cpart1 ε Z := Formalism.REAL.p0auxiliary_cpart1_real ε x Z
end ReciprocityTheory.ChartRestriction.DS
