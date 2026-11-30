-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.cp_mem_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:40:33.673201+00:00
-- url     : https://prove2.me/submissions/51753884-b8c3-4c9a-8fca-20fe0b2f9f68

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (J : Ideal R)
    {r : ℕ} (Φ : M ≃ₗ[R] (Fin r → R)) (x : M) :
    x ∈ (J • ⊤ : Submodule R M) ↔ ∀ t, Φ x t ∈ J := by
  constructor
  · intro hx
    induction hx using Submodule.smul_induction_on' with
    | smul a ha y _ =>
      intro t
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ ha
    | add y _ z _ hy hz =>
      intro t
      rw [map_add, Pi.add_apply]
      exact Ideal.add_mem _ (hy t) (hz t)
  · intro h
    have h1 : Φ x = ∑ t, Φ x t • (Pi.single t (1 : R) : Fin r → R) := by
      ext s
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : x = ∑ t, Φ x t • Φ.symm (Pi.single t (1 : R)) := by
      apply Φ.injective
      rw [map_sum]
      simpa only [map_smul, LinearEquiv.apply_symm_apply] using h1
    rw [h2]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem_smul (h t) trivial
end Formalism.ExponentWindows.E.GoodPlacesAlt
