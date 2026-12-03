-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.bijective_unit_app_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:50:15.911477+00:00
-- url     : https://prove2.me/submissions/b64fe56b-833d-48ee-b403-8aeb8267ae6e

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Theorems.hex_6e.hex_b2.Thm_GroundTheory_Arith_SchemeCoh_bijective_app_of_bijective_app_affine
import Theorems.hex_8f.hex_84.Thm_GroundTheory_Arith_SchemeCoh_bijective_pullbackUnitApp_of_isClosedImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (ψ : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent] (W : X.Opens)
    [IsClosedImmersion (ψ ∣_ W)]
    (hkill : ∀ V : X.Opens, IsAffineOpen V → V ≤ W → ∀ a : Γ(X, V), ψ.app V a = 0 →
      ∀ m : Γ(F, V), a • m = 0) :
    ∀ V ≤ W, Function.Bijective
      (((Scheme.Modules.pullbackPushforwardAdjunction ψ).unit.app F).app V) := by
  refine bijective_app_of_bijective_app_affine _ W fun V hV hVW => ?_
  have hE : W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 hVW
  have hci : IsClosedImmersion (ψ ∣_ V) := by
    have e := morphismRestrictRestrict ψ W (W.ι ⁻¹ᵁ V)
    have h := (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion e).1 inferInstance
    rwa [hE] at h
  have hVtop : V.ι ''ᵁ ⊤ = V := Scheme.Opens.ι_image_top V
  exact bijective_pullbackUnitApp_of_isClosedImmersion ψ F hV fun a ha m =>
    hkill _ (by rw [hVtop]; exact hV) (hVtop.le.trans hVW) a ha m
end GroundTheory.Arith.SchemeCoh
