-- Prove2me | solution 1 for PositivityTheory.RgHe3.CasimirBoundOperators.re_uOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:34:00.17973+00:00
-- url     : https://prove2.me/submissions/75557ceb-ca40-48e7-b178-f2a6dfaed39f

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
import Theorems.hex_02.hex_a9.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_uOp_apply
import Theorems.hex_37.hex_22.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_real_smul
import Theorems.hex_e9.hex_18.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirBoundOperators
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {Ω : Module.End ℂ M}
namespace PositivityTheory.RgHe3.CasimirBoundOperators
theorem _root_.solution (κ : ℝ) (x : M) : (⟪uOp Ω κ x, x⟫_ℂ).re = κ * ‖x‖ ^ 2 - (⟪Ω x, x⟫_ℂ).re := by
  rw [uOp_apply, inner_sub_left, Complex.sub_re, re_inner_real_smul, re_inner_self]
end PositivityTheory.RgHe3.CasimirBoundOperators
