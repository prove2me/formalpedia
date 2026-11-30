-- Prove2me | Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
-- name    : GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:13:12.621541+00:00
-- url     : https://prove2.me/theorems/2e6beece-bf5b-548f-a5c8-2bb62f03a8e2
-- title:
--   Anisotropic Unitary Compact
-- statement:
--   Definitions and structural lemmas for Anisotropic Unitary Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryCompact.lean

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
noncomputable section
namespace Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
section Topology
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable (R : Type*) [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
local notation "𝒩" => Fintype.card (ι × κ)
def readoff (A : Matrix (Fin 𝒩) (Fin 𝒩) R) : Matrix ι ι (R ⊗[K] E) := fun i j =>
  (coords b R).symm fun l => ∑ k, coords b R 1 k *
    A (Fintype.equivFin (ι × κ) (i, k)) (Fintype.equivFin (ι × κ) (j, l))
end Topology
section Star
variable {R : Type*} [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
def cstar (X : Matrix ι ι (R ⊗[K] E)) : Matrix ι ι (R ⊗[K] E) := (X.map (conjBase K E R))ᵀ
end Star
section Main
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable [NumberField K]
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))
end Main
end Anisotropic
end
end GroundTheory.Automorphic


