-- Prove2me | solution 1 for PositivityTheory.RgHe3.CasimirBoundOperators.bOp_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:09:25.4589+00:00
-- url     : https://prove2.me/submissions/2ac4b8a3-acff-4d25-ad6d-535b55ba2ba8

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
import Theorems.hex_32.hex_35.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_bOp_apply
import Theorems.hex_37.hex_22.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_real_smul
import Theorems.hex_e9.hex_18.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_self
import Theorems.hex_0a.hex_8b.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_uOp_symm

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
theorem _root_.solution (hΩ : ∀ x y, ⟪Ω x, y⟫_ℂ = ⟪x, Ω y⟫_ℂ) (κ R : ℝ) (x : M) :
    (⟪bOp Ω κ R x, x⟫_ℂ).re = ‖x‖ ^ 2 + (R ^ 2)⁻¹ * ‖uOp Ω κ x‖ ^ 2 := by
  rw [bOp_apply, inner_add_left, Complex.add_re, re_inner_real_smul, uOp_symm hΩ κ (uOp Ω κ x) x, re_inner_self,
    re_inner_self]
end PositivityTheory.RgHe3.CasimirBoundOperators
