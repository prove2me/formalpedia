-- Prove2me | solution 1 for GlobalTheory.NormalDescent.exists_mem_basicOpen_of_mem_basicOpen_normCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:56.412152+00:00
-- url     : https://prove2.me/submissions/17144e60-25b8-4143-ba28-5504f8217681

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeff
import Theorems.hex_3b.hex_25.Thm_GlobalTheory_NormalDescent_exists_prime_comap_eq_notMem
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalDescent
open Polynomial TensorProduct
open AlgebraicGeometry CategoryTheory
namespace GlobalTheory.NormalDescent
theorem _root_.solution : ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
    {V : X.Opens} (hV : IsAffineOpen V) [IsDomain Γ(X, V)] [IsIntegrallyClosed Γ(X, V)] (τ : Γ(Y, f ⁻¹ᵁ V))
    (x : X) (k : ℕ), x ∈ V → 1 ≤ k →
    x ∈ X.basicOpen (normCoeff (f.app V).hom (f.finite_app V hV) τ k) → ∃ y ∈ Y.basicOpen τ, f y = x := by
  intro X Y f _ V hV _ _ τ x k hxV hk hx
  have hU : IsAffineOpen (f ⁻¹ᵁ V) := hV.preimage f
  set px := hV.primeIdealOf ⟨x, hxV⟩ with hpx
  have hfx : hV.fromSpec px = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have hnot : normCoeff (f.app V).hom (f.finite_app V hV) τ k ∉ px.asIdeal := by
    have h1 : hV.fromSpec px ∈ X.basicOpen (normCoeff (f.app V).hom (f.finite_app V hV) τ k) := by
      rw [hfx]
      exact hx
    have h2 : px ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen (normCoeff (f.app V).hom (f.finite_app V hV) τ k) := h1
    rw [hV.fromSpec_preimage_basicOpen] at h2
    exact (PrimeSpectrum.mem_basicOpen _ _).mp h2
  obtain ⟨Q, hQ, hQp, hτQ⟩ :=
    exists_prime_comap_eq_notMem (f.app V).hom (f.finite_app V hV) τ px.asIdeal k hk hnot
  let q : Spec Γ(Y, f ⁻¹ᵁ V) := (⟨Q, hQ⟩ : PrimeSpectrum Γ(Y, f ⁻¹ᵁ V))
  refine ⟨hU.fromSpec q, ?_, ?_⟩
  · have h3 : q ∈ PrimeSpectrum.basicOpen τ := (PrimeSpectrum.mem_basicOpen _ _).mpr hτQ
    rw [← hU.fromSpec_preimage_basicOpen] at h3
    exact h3
  · have e := IsAffineOpen.SpecMap_appLE_fromSpec f hV hU le_rfl
    have e2 : f (hU.fromSpec q) = hV.fromSpec (Spec.map (f.appLE V (f ⁻¹ᵁ V) le_rfl) q) := by
      rw [← Scheme.Hom.comp_apply, ← e, Scheme.Hom.comp_apply]
    rw [e2, Scheme.Hom.appLE_eq_app, Spec.map_apply]
    have hq : PrimeSpectrum.comap (f.app V).hom q = px := PrimeSpectrum.ext hQp
    rw [hq, hfx]
end GlobalTheory.NormalDescent
