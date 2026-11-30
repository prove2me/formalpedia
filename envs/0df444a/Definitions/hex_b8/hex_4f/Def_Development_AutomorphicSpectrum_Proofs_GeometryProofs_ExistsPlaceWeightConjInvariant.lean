-- Prove2me | Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:49:47.628892+00:00
-- url     : https://prove2.me/theorems/b84f919a-c905-4b64-821b-a3c7f6ea905a
-- title:
--   Exists Place Weight Conj Invariant
-- statement:
--   Definitions and structural lemmas for Exists Place Weight Conj Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPlaceWeightConjInvariant.lean

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
namespace PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def blockSq (z : (Σ k, ι k) → ℂ) (k : K) : ℝ := ∑ i, ‖z ⟨k, i⟩‖ ^ 2
def prMap (z : (Σ k, ι k) → ℂ) : (Σ k, ι k × ι k) → ℂ :=
  fun q => z ⟨q.1, q.2.1⟩ * (starRingEnd ℂ) (z ⟨q.1, q.2.2⟩) / (blockSq z q.1 : ℂ)
def nzBlocks (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] : Set ((Σ k, ι k) → ℂ) :=
  {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}
def unitBlocks (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] : Set ((Σ k, ι k) → ℂ) :=
  {z | ∀ k, blockSq z k = 1}
variable {Ω : Type} [Field Ω] {F : Type} [Field F] [NumberField F]
def overSet (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (σ : F →+* ℂ) : Set ((Σ k, ι k) → ℂ) :=
  {z | z ∈ unitBlocks K ι ∧ PtOver y φ σ z}
def cj (z : (Σ k, ι k) → ℂ) : (Σ k, ι k) → ℂ := fun p => (starRingEnd ℂ) (z p)
end PlaceWeightSmooth
end GlobalTheory.CompanionTheory.Ar.Flat


