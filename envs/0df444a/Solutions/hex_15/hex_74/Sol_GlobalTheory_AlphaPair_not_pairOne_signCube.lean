-- Prove2me | solution 1 for GlobalTheory.AlphaPair.not_pairOne_signCube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:51:44.387756+00:00
-- url     : https://prove2.me/submissions/6b45e842-d921-4432-bf02-f5c4defc1e40

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_56.hex_44.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_MulSelfEqOneOfWeilIsInv
import Definitions.hex_63.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SemiAbelianAxisTangent
import Definitions.hex_2f.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Jets_CubWeilOneIffPairOne
import Theorems.hex_3d.hex_73.Thm_GlobalTheory_AlphaPair_PairOne_cubWeil
import Theorems.hex_0a.hex_d4.Thm_GlobalTheory_UU_BiTriv_cubWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlphaPair
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable {L : RigLB G} {c : CubicalStr G L} {N : ℕ} {T : Over S} {x y : T ⟶ G}
namespace GlobalTheory.AlphaPair
theorem _root_.solution :
    ¬ PairOne GlobalTheory.UU.SignCube.cub 2 (GlobalTheory.UU.SignCube.p₁ (𝟙_ _)) (GlobalTheory.UU.SignCube.p₂ (𝟙_ _)) := fun h =>
  GlobalTheory.UU.SignCube.not_cubWeil_one (h.cubWeil (GlobalTheory.UU.SignCube.sq_eq_one _) (GlobalTheory.UU.SignCube.sq_eq_one _))
end GlobalTheory.AlphaPair
