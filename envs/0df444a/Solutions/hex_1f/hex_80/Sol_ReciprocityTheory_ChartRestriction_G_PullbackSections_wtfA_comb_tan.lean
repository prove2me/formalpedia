-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_comb_tan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:57.15013+00:00
-- url     : https://prove2.me/submissions/7d27105d-cb90-4091-910a-e84a648880ac

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_5e.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_pre_prod
import Theorems.hex_d1.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_dualNumberZero_comp_scalar
import Theorems.hex_ee.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_dualNumberZero_comp_tangent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution {m : ℕ} (V : Fin m → (tEps x ⟶ Xo.univ.t.G)) (hV : ∀ j, IsTanAt x (V j).left)
    (a : Fin m → S) : IsTanAt x (wtfA_comb x V a).left := by
  refine ⟨Over.w _, ?_⟩
  have h1 : dualNumberZeroSection x ≫ wtfA_comb x V a = 1 := by
    unfold wtfA_comb
    rw [wtfA_pre_prod]
    refine (Finset.prod_congr rfl fun j _ => ?_).trans Finset.prod_const_one
    rw [← Category.assoc, dualNumberZero_comp_scalar, dualNumberZero_comp_tangent x (hV j)]
  exact congrArg CommaMorphism.left h1
end ReciprocityTheory.ChartRestriction.G.PullbackSections
