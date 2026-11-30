-- Prove2me | Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:50:12.537268+00:00
-- url     : https://prove2.me/theorems/d10f1a78-1e7a-4340-8bf3-fde5e98aae92
-- title:
--   Unipotent Matrix Coefficients Mem
-- statement:
--   Definitions and structural lemmas for Unipotent Matrix Coefficients Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoefficientsMem.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CommRepBlocks
open Module Matrix
variable {G : Type} [CommGroup G] [TopologicalSpace G] (H : Set G) (S : Submodule ℂ (G → ℂ))
def BlockHyp : Prop :=
  ∀ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (χ : G → ℂ),
    (∀ s, IsNilpotent (ρ s - χ s • (1 : Matrix (Fin d) (Fin d) ℂ))) → (∀ γ ∈ H, ρ γ = 1) →
    (∀ i j, Continuous fun s => ρ s i j) → ∀ i j, (fun s => ρ s i j) ∈ S
end GlobalTheory.CommRepBlocks


