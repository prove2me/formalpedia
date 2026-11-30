-- Prove2me | solution 1 for P2M_GlobalTheory_AdmLoc_SameSS_of_exact__44dd2ac5e315
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:17:00.972895+00:00
-- url     : https://prove2.me/submissions/8bcefe2c-f7ac-45c1-972d-28e13c9e9fa2

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Theorems.hex_fe.hex_e7.Thm_P2M_GlobalTheory_AdmLoc_SameSS_refl__e7322e260c8d
import Theorems.hex_7d.hex_cd.Thm_GlobalTheory_AdmLoc_SameSS_of_exact_of_exact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {O G : Type} [CommRing O] [Group G]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
  [AddCommGroup C] [Module O C] [AddCommGroup C'] [Module O C']
variable {π : Representation O G M} {π' : Representation O G M'} {α : Representation O G A}
  {α' : Representation O G A'} {γ : Representation O G C} {γ' : Representation O G C'}
namespace GlobalTheory.AdmLoc
namespace SameSS
theorem _root_.solution {f : A →ₗ[O] M} {p : M →ₗ[O] C}
    (ef : ∀ g x, f (α g x) = π g (f x)) (ep : ∀ g x, p (π g x) = γ g (p x))
    (hf : Function.Injective f) (hp : Function.Surjective p) (H : Function.Exact f p)
    (h : IsFiniteLength (MonoidAlgebra O G) π.asModule) : SameSS π (α.prod γ) :=
  SameSS.of_exact_of_exact ef ep hf hp H (f' := LinearMap.inl O A C) (p' := LinearMap.snd O A C)
    (α' := α) (γ' := γ) (fun g x => by simp) (fun g x => by simp)
    LinearMap.inl_injective LinearMap.snd_surjective .inl_snd
    (SameSS.refl' (IsFiniteLength.of_injective (M := α.asModule) (N := π.asModule) (f := asModuleMap f ef) h hf))
    (SameSS.refl' (IsFiniteLength.of_surjective (M := π.asModule) (N := γ.asModule) (f := asModuleMap p ep) h hp))
end SameSS
end GlobalTheory.AdmLoc
