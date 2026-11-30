-- Prove2me | solution 1 for GlobalTheory.affineSpace_over_integral_affine_open_smooth_integral_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:39:57.912795+00:00
-- url     : https://prove2.me/submissions/f809aad0-de41-43e8-a7a5-b2ad4c51444a

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_d8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormal
import Theorems.hex_01.hex_39.Thm_GlobalTheory_smooth_affineSpace_over_of_isAffine
import Theorems.hex_5a.hex_b3.Thm_GlobalTheory_isIntegrallyClosed_stalk_spec_field
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (X : Scheme.{0}) (K : Type) [Field K] (s : X ⟶ Spec (.of K)), Smooth s →
    ∀ (V : X.Opens), IsAffineOpen V → IsIntegral V.toScheme → ∀ (ι : Type) [Finite ι],
    Smooth ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ∧
    LocallyOfFiniteType ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ∧
    IsIntegral 𝔸(ι; V.toScheme) ∧
    ∀ t : 𝔸(ι; V.toScheme), IsIntegrallyClosed (𝔸(ι; V.toScheme).presheaf.stalk t) := by
  intro X K _ s hs V hV hint ι _
  have : IsAffine V.toScheme := hV
  have : Smooth (𝔸(ι; V.toScheme) ↘ V.toScheme) := smooth_affineSpace_over_of_isAffine _ ι
  have h1 : Smooth ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) := inferInstance
  refine ⟨h1, inferInstance, inferInstance, fun t ↦ ?_⟩
  have : Smooth (((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ≫ s) := inferInstance
  exact (forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth
    (((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ≫ s)
    (fun y ↦ ⟨inferInstance, isIntegrallyClosed_stalk_spec_field K y⟩) t).2
end GlobalTheory
