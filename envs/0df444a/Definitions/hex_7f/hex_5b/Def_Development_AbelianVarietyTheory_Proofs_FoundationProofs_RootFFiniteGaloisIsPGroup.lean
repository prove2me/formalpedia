-- Prove2me | Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:37:32.646258+00:00
-- url     : https://prove2.me/theorems/7f5b879a-d8b9-4696-a069-44692ec8d2a6
-- title:
--   Root FFinite Galois Is PGroup
-- statement:
--   Definitions and structural lemmas for Root FFinite Galois Is PGroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
namespace GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
def levSub (X : Tower Ω ε) (M : ℕ) : IntermediateField Ω X.K where
  carrier := {f | Lev X M f}
  mul_mem' := fun ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
  add_mem' := fun ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
  algebraMap_mem' := fun c γ _ => AlgEquiv.commutes _ c
  inv_mem' := fun x hx γ hγ => by rw [map_inv₀, hx γ hγ]
theorem algebraMap_mem_rootF (X : Tower Ω ε) (M₀ M m : ℕ) (U : X.K) {f : X.K} (hf : Lev X M f) :
    algebraMap X.K (AlgebraicClosure X.K) f ∈ rootF X M₀ M m U :=
  subset_adjoin _ _ (Or.inl ⟨f, hf, rfl⟩)
end GlobalTheory.KZ.ES.RootGal


