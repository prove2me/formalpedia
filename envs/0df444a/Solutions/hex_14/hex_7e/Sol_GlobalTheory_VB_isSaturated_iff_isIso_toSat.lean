-- Prove2me | solution 1 for GlobalTheory.VB.isSaturated_iff_isIso_toSat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:24:54.449666+00:00
-- url     : https://prove2.me/submissions/678b2651-2099-43e1-bd46-ec9c12b25348

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_31.hex_7a.Thm_P2M_GlobalTheory_VB_germ_cokernel___eq_zero_iff_5fe33d31694a
import Theorems.hex_66.hex_2b.Thm_P2M_GlobalTheory_VB_isSaturated_sat__d4c132be90ee
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_d3.hex_81.Thm_GlobalTheory_QCoh_epi_of_locally_app_surjective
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
theorem _root_.solution (i : G ⟶ F) [Mono i] : IsSaturated i ↔ IsIso (toSat i) := by
  refine ⟨fun h => ?_, fun h => IsTorsionFree.of_mono (G := cokernel (toSat i ≫ satι i))
    (isSaturated_satι i) (cokernelEpiComp (toSat i) (satι i)).hom⟩
  have : Epi (toSat i) := QCoh.epi_of_locally_app_surjective _ fun V x hx =>
    ⟨V, hx, le_rfl, fun s => by
      obtain ⟨t, ht⟩ := (QCoh.exact_app_of_exact_of_mono (ShortComplex.exact_cokernel i) V _).1
        (h V (genericPoint_mem hx) _ ((germ_cokernel_π_eq_zero_iff i _ _).2
          ((satSub i).incl_app_mem s)))
      exact ⟨t, (satSub i).incl_app_injective V ht⟩⟩
  exact isIso_of_mono_of_epi _
end GlobalTheory.VB
