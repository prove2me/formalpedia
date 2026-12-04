-- Prove2me | solution 1 for UpperTheory.V.Loc.OrdinaryDeformation.dord_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:28.824407+00:00
-- url     : https://prove2.me/submissions/8917f3b5-9af4-4f46-ad0c-6211f470fbbc

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Theorems.hex_0a.hex_b1.Thm_UpperTheory_V_Loc_OrdinaryDeformation_map_conjBy
import Theorems.hex_97.hex_7d.Thm_UpperTheory_V_Loc_OrdinaryDeformation_map_sub_one
import Theorems.hex_3b.hex_04.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dcr_map
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_83.hex_ac.Thm_UpperTheory_Reformulated_B_SignActionTheta_map_conjBy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O)
variable {D} {B B' C E : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B]
  [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [CommRing C] [Algebra ℚ_[l] C] [Module.Finite ℚ_[l] C]
  [CommRing E] {r₁ : GQ l →* GG 3 E}
variable [Algebra O E]
namespace UpperTheory.V.Loc.OrdinaryDeformation
theorem _root_.solution (f : B →ₐ[ℚ_[l]] B') (hf : Function.Surjective f) {π : B →+* E} {π' : B' →+* E}
    (hπ : π'.comp (f : B →+* B') = π) {r : GQ l →* GG 3 B} (hr : D.InDord π r) :
    D.InDord π' ((GG.map (f : B →+* B')).comp r) := by
  obtain ⟨u, n, hu, hn, hn', rfl⟩ := hr
  refine ⟨(GG.map (f : B →+* B')).comp u, Matrix.GeneralLinearGroup.map (f : B →+* B') n,
    ⟨dcr_map f hf hπ hu.toInDcrAt, fun g a b h => ?_⟩, fun a b => ?_, fun a b h => ?_, map_conjBy _ n u⟩
  · change (f : B →+* B') ((u g).mat a b) = 0
    rw [hu.tri g a b h, map_zero]
  · rw [map_sub_one, RingHom.mem_ker, ← RingHom.comp_apply, hπ]
    exact hn a b
  · rw [map_sub_one, hn' a b h, map_zero]
end UpperTheory.V.Loc.OrdinaryDeformation
