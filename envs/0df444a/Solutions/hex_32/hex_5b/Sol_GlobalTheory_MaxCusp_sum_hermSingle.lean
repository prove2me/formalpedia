-- Prove2me | solution 1 for GlobalTheory.MaxCusp.sum_hermSingle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:37:30.649929+00:00
-- url     : https://prove2.me/submissions/14e286f5-d153-4c38-b371-5106b7857760

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable (ι : Type) (d : ℕ)
variable {ι d}
namespace GlobalTheory.MaxCusp
theorem _root_.solution (b : hermSub ι d) :
    b = ∑ i0, ∑ k0, hermSingle i0 k0 (fun τ => b.1 τ i0 k0 / 2) := by
  apply Subtype.ext
  funext τ i k
  simp only [Submodule.coe_sum, Finset.sum_apply, hermSingle, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_add_distrib, ite_and]
  simp [b.2 τ k i, map_ofNat]
end GlobalTheory.MaxCusp
