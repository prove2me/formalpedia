-- Prove2me | solution 1 for GlobalTheory.exists_algHom_algebraicClosure_apply_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:53:55.559804+00:00
-- url     : https://prove2.me/submissions/8ef177b8-c759-44b2-8a58-1fa01e1ef054

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_9a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomInjectiveApplyOfTranscendental
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomAlgebraicClosureApplyEqPow
import Theorems.hex_8e.hex_63.Thm_GlobalTheory_GenericValue_exists_algHom_of_isTranscendenceBasis
import Theorems.hex_4b.hex_9a.Thm_GlobalTheory_algebraicIndependent_update_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] (K0 : Subfield Ω) (x : Ω), Transcendental K0 x → ∀ m : ℕ, 0 < m →
      ∃ τ : Ω →ₐ[K0] AlgebraicClosure Ω, τ x = algebraMap Ω (AlgebraicClosure Ω) x ^ m := by
  intro Ω _ K0 x hx m hm
  classical
  have h1 : AlgebraicIndepOn K0 id ({x} : Set Ω) :=
    algebraicIndependent_unique_type_iff.2 hx
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset h1
  let i₀ : s := ⟨x, hxs rfl⟩
  have h2 := (algebraicIndependent_update_pow hs.1 i₀ hm).map'
    (f := IsScalarTower.toAlgHom K0 Ω (AlgebraicClosure Ω))
    (algebraMap Ω (AlgebraicClosure Ω)).injective
  obtain ⟨j, hj⟩ := GlobalTheory.GenericValue.exists_algHom_of_isTranscendenceBasis hs h2
  exact ⟨j, by simpa [i₀] using hj i₀⟩
end GlobalTheory
