-- Prove2me | Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:47:27.23645+00:00
-- url     : https://prove2.me/theorems/d248e723-d6fe-5a4a-b710-8cf035ac38c4
-- title:
--   Exists Fixed Of Finset
-- statement:
--   Definitions and structural lemmas for Exists Fixed Of Finset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.RestT
section Local
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
def IsOpFam (δ : G →* (X →L[ℂ] X)) (ρ : G →* (H →L[ℂ] H)) (A : X → X → (H →L[ℂ] H)) : Prop :=
  ∀ y ξ, ∀ T ∈ homIn δ ρ ⊤, ∀ x, A y ξ (T x) = ⟪ξ, x⟫_ℂ • T y
end Local
section Tensor
variable {ι G H : Type} {Γ Hs : ι → Type} [Group G] [∀ i, Group (Γ i)] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [∀ i, NormedAddCommGroup (Hs i)] [∀ i, InnerProductSpace ℂ (Hs i)]
  {a : ∀ i, Hs i → (H →L[ℂ] H)} {ξ : ∀ i, Hs i} {w : H}
def pr (hc : ∀ i j, i ≠ j → ∀ y y', Commute (a i y) (a j y')) (s : Finset ι) (y : ∀ i, Hs i) : H →L[ℂ] H :=
  s.noncommProd (fun i => a i (y i)) fun i _ j _ h => hc i j h _ _
variable (hc : ∀ i j, i ≠ j → ∀ y y', Commute (a i y) (a j y'))
open Classical in

def pureVec (ξ : ∀ i, Hs i) (w : H) (y : ∀ i, Hs i) : H :=
  if h : {i | y i ≠ ξ i}.Finite then pr hc h.toFinset y w else 0
variable {p : ∀ i, G →* Γ i} {e : ∀ i, Γ i →* G} {δ : ∀ i, Γ i →* (Hs i →L[ℂ] Hs i)} {π : G →* (H →L[ℂ] H)}
end Tensor
section Select
variable {ι H : Type} {X : ι → Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)]
end Select
end GlobalTheory.CompanionTheory.RestT
end


