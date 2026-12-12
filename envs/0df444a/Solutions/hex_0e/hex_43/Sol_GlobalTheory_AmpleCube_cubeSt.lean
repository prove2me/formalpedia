-- Prove2me | solution 1 for GlobalTheory.AmpleCube.cubeSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:23.582507+00:00
-- url     : https://prove2.me/submissions/649b2b15-7205-4f92-97bf-56241e3d3c3b

import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_0f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeTheoremPicardGroup
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsGenThetaOfIsAbelianScheme
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidCube
import Theorems.hex_b7.hex_2f.Thm_GlobalTheory_AmpleCube_cube_pic_of_gen
import Theorems.hex_93.hex_51.Thm_GlobalTheory_exists_gen_theta_of_isAbelianScheme
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AmpleRigid
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpleCube
open GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.CubeThm
namespace GlobalTheory.AmpleCube
theorem _root_.solution : CubeSt := by
  intro K _ _ A _ _ hA L hL hamp c x y z
  obtain ⟨M, hM, rfl⟩ := GlobalTheory.CechPic.cls_surj c
  exact cube_pic_of_gen A M hM (GlobalTheory.exists_gen_theta_of_isAbelianScheme K A hA M hM) x y z
end GlobalTheory.AmpleCube
