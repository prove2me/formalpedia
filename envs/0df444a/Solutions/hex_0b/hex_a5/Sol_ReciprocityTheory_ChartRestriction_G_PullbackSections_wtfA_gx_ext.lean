-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_gx_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:25:51.371274+00:00
-- url     : https://prove2.me/submissions/2320ae91-a663-4a11-b8cb-887034cad29c

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
variable {S : Type} [CommRing S]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution {W : Scheme.{0}} {x : Sp S ⟶ Xo.X} (f₁ f₂ : W ⟶ Gx x)
    (h₁ : f₁ ≫ (fst (Over.mk x) Xo.univ.t.G).left = f₂ ≫ (fst (Over.mk x) Xo.univ.t.G).left)
    (h₂ : f₁ ≫ (snd (Over.mk x) Xo.univ.t.G).left = f₂ ≫ (snd (Over.mk x) Xo.univ.t.G).left) : f₁ = f₂ := pullback.hom_ext h₁ h₂
end ReciprocityTheory.ChartRestriction.G.PullbackSections
