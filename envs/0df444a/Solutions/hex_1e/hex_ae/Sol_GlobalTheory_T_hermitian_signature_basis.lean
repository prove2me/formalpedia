-- Prove2me | solution 1 for GlobalTheory.T.hermitian_signature_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:39:37.319804+00:00
-- url     : https://prove2.me/submissions/d8886ee8-8cd7-4dbc-b519-1fb5c00972e2

import Mathlib
import Definitions.hex_3e.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasis
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_ff.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasisStatement
import Theorems.hex_35.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AdaptedEx_exists_adapted_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (K W : Type) [Field K] [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ρ : 𝓞 E →+* Module.End K W) (ρH : 𝓞 E →+* Module.End K (W × Module.Dual K W)) (bar : 𝓞 E ≃+* 𝓞 E) (σ σ' : E →+* K) (p q : ℕ) (v : Fin p → W) (w : Fin q → W), (∀ a y, (ρH a y).1 = ρ a y.1) → (∀ a φ, ρH a (0, φ) = (0, φ ∘ₗ ρ (bar a))) → (∀ a : 𝓞 E, σ' (a : E) = σ (bar a : 𝓞 E)) → (∀ a, bar (bar a) = a) → LinearIndependent K v → Submodule.span K (Set.range v) = HT.eigSp ρ σ → LinearIndependent K w → Submodule.span K (Set.range w) = HT.eigSp ρ σ' → ∃ u, IsAdapted ρH σ v w u ∧ LinearIndependent K u ∧ Submodule.span K (Set.range u) = HT.eigSp ρH σ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx.exists_adapted_basis | exact GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx.exists_adapted_basis | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx.exists_adapted_basis <;> assumption)
end _root_.GlobalTheory.T
