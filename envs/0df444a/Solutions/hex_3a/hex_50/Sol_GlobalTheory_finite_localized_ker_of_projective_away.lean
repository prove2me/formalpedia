-- Prove2me | solution 1 for GlobalTheory.finite_localized_ker_of_projective_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:13:21.590747+00:00
-- url     : https://prove2.me/submissions/48e2ebc2-f8be-47da-9ac7-f586bb141f49

import Mathlib
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationProjectiveKernelFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M]
  (hP : Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) M))
  (n : ℕ) (π : (Fin n → A) →ₗ[A] M) (hπ : Function.Surjective π) :
  Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) (LinearMap.ker π)) := by
  set S := Submonoid.powers f
  let πf := LocalizedModule.map S π
  have hsurj : Function.Surjective πf := LocalizedModule.map_surjective S π hπ
  have : Module.Finite (Localization.Away f) (LocalizedModule S M) := Module.Finite.of_surjective πf hsurj
  have : Module.FinitePresentation (Localization.Away f) (LocalizedModule S M) :=
    Module.finitePresentation_of_projective _ _
  have hfg : (LinearMap.ker πf).FG := Module.FinitePresentation.fg_ker πf hsurj
  have : Module.Finite (Localization.Away f) (LinearMap.ker πf) := Module.Finite.iff_fg.mpr hfg
  let ι := LocalizedModule.map S (LinearMap.ker π).subtype
  have hinj : Function.Injective ι := LocalizedModule.map_injective S _ (LinearMap.ker π).injective_subtype
  have hex : Function.Exact ι πf := LocalizedModule.map_exact S _ π (LinearMap.exact_subtype_ker_map π)
  have hr : LinearMap.range ι = LinearMap.ker πf := LinearMap.exact_iff.mp hex |>.symm
  let e : LocalizedModule S (LinearMap.ker π) ≃ₗ[Localization.Away f] LinearMap.ker πf :=
    (LinearEquiv.ofInjective ι hinj).trans (LinearEquiv.ofEq _ _ hr)
  exact Module.Finite.equiv e.symm
end GlobalTheory
