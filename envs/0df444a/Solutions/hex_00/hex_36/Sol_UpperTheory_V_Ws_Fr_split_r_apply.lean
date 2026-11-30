-- Prove2me | solution 1 for UpperTheory.V.Ws.Fr.split_r_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:48:04.12814+00:00
-- url     : https://prove2.me/submissions/5cacb90e-a1ca-459b-8620-8f14dfdd4af2

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_da.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FGe
import Definitions.hex_40.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanDefs
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
noncomputable section
open UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
open UpperTheory.V.Ws.Fr
variable {O Γ : Type} [CommRing O] [Group Γ] (Φ : Fr O Γ) {R : Type} [CommRing R]
variable [TopologicalSpace Γ]
variable (a : O →+* R)
variable {Φ a}
omit [TopologicalSpace Γ]
namespace UpperTheory.V.Ws.Fr
theorem _root_.solution (g : Γ) (i j : Fin 4) : (Φ.split a).r g i j = if i = j then a (Φ.χ i g) else 0 := by
  simp only [Fr.split, mapRep_apply, diagRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_apply]
  split_ifs <;> simp
end UpperTheory.V.Ws.Fr
