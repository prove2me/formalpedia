-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.aut_eq_one_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:49:29.88893+00:00
-- url     : https://prove2.me/submissions/22e6883a-edf1-4164-bdbf-a9f5256873b2

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup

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
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] (S : Set E)
    (ρ : adjoin F S ≃ₐ[F] adjoin F S) (h : ∀ x : adjoin F S, (x : E) ∈ S → ρ x = x) : ρ = 1 := by
  ext ⟨x, hx⟩
  congr 1
  change ρ ⟨x, hx⟩ = ⟨x, hx⟩
  induction hx using adjoin_induction with
  | mem x hx => exact h _ hx
  | algebraMap c => exact ρ.commutes c
  | add x y hx hy ihx ihy =>
    change ρ (⟨x, hx⟩ + ⟨y, hy⟩) = ⟨x, hx⟩ + ⟨y, hy⟩
    rw [map_add, ihx, ihy]
  | inv x hx ihx =>
    change ρ (⟨x, hx⟩⁻¹) = ⟨x, hx⟩⁻¹
    rw [map_inv₀, ihx]
  | mul x y hx hy ihx ihy =>
    change ρ (⟨x, hx⟩ * ⟨y, hy⟩) = ⟨x, hx⟩ * ⟨y, hy⟩
    rw [map_mul, ihx, ihy]
end GlobalTheory.KZ.ES.RootGal
