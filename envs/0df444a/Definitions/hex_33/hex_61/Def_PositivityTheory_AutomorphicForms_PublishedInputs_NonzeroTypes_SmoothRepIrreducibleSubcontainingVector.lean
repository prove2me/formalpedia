-- Prove2me | Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:04:33.713606+00:00
-- url     : https://prove2.me/theorems/3361ca6e-182b-596a-b4b1-d054a726f5f9
-- title:
--   Smooth Rep Irreducible Subcontaining Vector
-- statement:
--   Definitions and structural lemmas for Smooth Rep Irreducible Subcontaining Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SmoothRepIrreducibleSubcontainingVector.lean

import Definitions.hex_54.hex_84.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_KIface
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.NonzeroTypeTheory
def SmoothRepInvariantComplement : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (m : ℕ)
    (V : Representation ℂ K (Fin m → ℂ)), GlobalTheory.PRep.IsSmooth V →
    ∀ U : Submodule ℂ (Fin m → ℂ), (∀ k, ∀ u ∈ U, V k u ∈ U) →
      ∃ S : Submodule ℂ (Fin m → ℂ), IsCompl U S ∧ ∀ k, ∀ s ∈ S, V k s ∈ S
def SmoothRepIrreducibleSubcontainingVector : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (m : ℕ)
    (V : Representation ℂ K (Fin m → ℂ)), GlobalTheory.PRep.IsSmooth V → ∀ v0 : Fin m → ℂ, v0 ≠ 0 →
      ∃ (S : Submodule ℂ (Fin m → ℂ)) (p : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)),
        S ≠ ⊥ ∧ (∀ k, ∀ s ∈ S, V k s ∈ S) ∧
        (∀ S' : Submodule ℂ (Fin m → ℂ), S' ≤ S → (∀ k, ∀ s ∈ S', V k s ∈ S') → S' = ⊥ ∨ S' = S) ∧
        (∀ v, p v ∈ S) ∧ (∀ s ∈ S, p s = s) ∧ (∀ k v, p (V k v) = V k (p v)) ∧ p v0 ≠ 0
def SmoothRepMinimalSubrepresentation : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (m : ℕ)
    (V : Representation ℂ K (Fin m → ℂ)), GlobalTheory.PRep.IsSmooth V → ∀ S : Submodule ℂ (Fin m → ℂ), S ≠ ⊥ →
      (∀ k, ∀ s ∈ S, V k s ∈ S) →
      (∀ S' : Submodule ℂ (Fin m → ℂ), S' ≤ S → (∀ k, ∀ s ∈ S', V k s ∈ S') → S' = ⊥ ∨ S' = S) →
      ∃ (d : ℕ) (ξ : Representation ℂ K (Fin d → ℂ)) (ι : (Fin d → ℂ) →ₗ[ℂ] (Fin m → ℂ)),
        Function.Injective ι ∧ LinearMap.range ι = S ∧ (∀ k v, V k (ι v) = ι (ξ k v)) ∧ ξ.IsIrreducible ∧
        GlobalTheory.PRep.IsSmooth ξ
def SchurInjectiveFromIrreducible : Prop :=
  ∀ (K : Type) [Group K] (d : ℕ) (ξ : Representation ℂ K (Fin d → ℂ)), ξ.IsIrreducible →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K W) (g : (Fin d → ℂ) →ₗ[ℂ] W), g ≠ 0 →
      (∀ k v, g (ξ k v) = ρ k (g v)) → Function.Injective g
end UpperTheory.NonzeroTypeTheory


