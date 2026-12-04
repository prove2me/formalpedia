-- Prove2me | solution 1 for GlobalTheory.VB.Sub.range_stalkLinear_ofGeneric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:09:37.081485+00:00
-- url     : https://prove2.me/submissions/72fbd824-00a3-4fa1-83f5-130a88705036

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem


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
namespace Sub
theorem _root_.solution (N : Submodule X.functionField (genStalk F)) :
    LinearMap.range (stalkLinear (Sub.ofGeneric N).incl (genericPoint X)) = N := by
  refine le_antisymm ?_ fun t ht => ?_
  · rintro _ ⟨t, rfl⟩
    obtain ⟨V, hV, s, rfl⟩ := (Sub.ofGeneric N).toMod.presheaf.exists_germ_eq t
    rw [QCoh.stalkLinear_germ]
    exact (Sub.ofGeneric N).incl_app_mem s hV
  · obtain ⟨V, hV, s, rfl⟩ := F.presheaf.exists_germ_eq t
    exact ⟨_, QCoh.stalkLinear_germ _ _ hV ((Sub.ofGeneric N).mkSec s fun _ => ht)⟩
end Sub
end GlobalTheory.VB
