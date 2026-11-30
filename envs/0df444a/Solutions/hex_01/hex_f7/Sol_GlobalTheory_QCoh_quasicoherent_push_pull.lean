-- Prove2me | solution 1 for GlobalTheory.QCoh.quasicoherent_push_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:18:21.342836+00:00
-- url     : https://prove2.me/submissions/05be736f-6178-4ea9-ab28-f8441856d393

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Theorems.hex_51.hex_6d.Thm_GlobalTheory_QCoh_finite_sections_pushforward
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_89.hex_ea.Thm_GlobalTheory_QCoh_shortExact_map_pushforward
import Theorems.hex_aa.hex_7e.Thm_GlobalTheory_QCoh_exact_map_pullback
import Theorems.hex_6d.hex_07.Thm_GlobalTheory_QCoh_shortExact_map_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
namespace GlobalTheory.QCoh
theorem _root_.solution {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (QuasiCompact f → QuasiSeparated f → ∀ F : X.Modules, F.IsQuasicoherent →
      ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent) ∧
    (IsFinite f ∨ IsClosedImmersion f → ∀ F : X.Modules, F.IsQuasicoherent →
      (∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(F, U)) →
      ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent ∧
        ∀ V : Y.Opens, IsAffineOpen V →
          Module.Finite Γ(Y, V) Γ((Scheme.Modules.pushforward f).obj F, V)) ∧
    (IsAffineHom f → ∀ S : ShortComplex X.Modules, S.ShortExact → S.X₂.IsQuasicoherent →
      S.X₃.IsQuasicoherent → (S.map (Scheme.Modules.pushforward f)).ShortExact) ∧
    (∀ G : Y.Modules, G.IsQuasicoherent →
      ((Scheme.Modules.pullback f).obj G).IsQuasicoherent ∧
      ∀ (U : X.Opens) (V : Y.Opens), IsAffineOpen U → IsAffineOpen V → ∀ e : U ≤ f ⁻¹ᵁ V,
        letI := appLEAlgebra f e
        letI := appLEModule f ((Scheme.Modules.pullback f).obj G) e
        haveI := appLE_isScalarTower f ((Scheme.Modules.pullback f).obj G) e
        IsBaseChange Γ(X, U) (pullbackSections f G e)) ∧
    (∀ S : ShortComplex Y.Modules, S.Exact → Epi S.g →
      (S.map (Scheme.Modules.pullback f)).Exact ∧ Epi (S.map (Scheme.Modules.pullback f)).g) ∧
    (Flat f → ∀ S : ShortComplex Y.Modules, S.ShortExact → S.X₁.IsQuasicoherent →
      S.X₂.IsQuasicoherent → (S.map (Scheme.Modules.pullback f)).ShortExact) := by
  refine ⟨fun _ _ F _ ↦ inferInstance, fun hf F _ hF ↦ ?_,
    fun _ S hS _ _ ↦ shortExact_map_pushforward f hS,
    fun G _ ↦ ⟨inferInstance, fun _ _ hU hV e ↦ isBaseChange_pullbackSections f G hU hV e⟩,
    fun S hS _ ↦ exact_map_pullback f hS, fun _ S hS _ _ ↦ shortExact_map_pullback f hS⟩
  have : IsFinite f := hf.elim id fun _ ↦ inferInstance
  exact ⟨inferInstance, fun V hV ↦
    finite_sections_pushforward f F hV (hF := hF _ (hV.preimage f))⟩
end GlobalTheory.QCoh
