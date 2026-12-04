-- Prove2me | solution 1 for P2M_GlobalTheory_VB_isIso_sat__of_genRank_eq_bc4f695c6aa5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:07:57.544563+00:00
-- url     : https://prove2.me/submissions/440417a1-866d-4c34-b7f7-3f2afac9c43b

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_QCoh_stalkLinear_injective
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_b6.hex_26.Thm_GlobalTheory_Twist_isIso_of_bijective
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {r s : ℕ}
variable [IsIntegral X]
namespace GlobalTheory.VB
theorem _root_.solution (i : G ⟶ F) [Mono i] [IsFiniteQC F] (h : genRank G = genRank F) :
    IsIso (satι i) := by
  have e : LinearMap.range (stalkLinear i (genericPoint X)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (K := X.functionField)
      ((LinearMap.finrank_range_of_inj (QCoh.stalkLinear_injective i _)).trans h)
  exact Twist.isIso_of_bijective _ fun V => ⟨(satSub i).incl_app_injective V, fun s =>
    ⟨(satSub i).mkSec s fun _ => e.ge trivial, rfl⟩⟩
end GlobalTheory.VB
