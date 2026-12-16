-- Prove2me | solution 1 for GlobalTheory.T.pointwise_cocycle_on_cover_extends_up_to_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:54:26.64546+00:00
-- url     : https://prove2.me/submissions/9c026881-e940-4fb2-967a-ea421ed21f17

import Mathlib
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseCocycleOnCoverExtendsUpToCoboundary
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_fa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseCocycleOnCoverExtendsUpToCoboundaryStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c0.hex_aa.Thm_GlobalTheory_PtExt_CocExt_cocycle_extends


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (X : Over (Sp R)) (K : Type) (W : K → X.left.Opens), ⨆ i, W i = ⊤ → ∀ u : Fn1 X, IsCoc W u → ∃ u' : Fn1 X, IsCoc (whole X) u' ∧ Cohom W u u' := by
  first | exact @GlobalTheory.PtExt.CocExt.cocycle_extends | exact GlobalTheory.PtExt.CocExt.cocycle_extends | (intros; apply GlobalTheory.PtExt.CocExt.cocycle_extends <;> assumption)
end _root_.GlobalTheory.T
