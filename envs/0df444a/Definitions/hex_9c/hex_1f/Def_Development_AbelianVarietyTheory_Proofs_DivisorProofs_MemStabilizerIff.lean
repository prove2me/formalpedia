-- Prove2me | Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:32.950036+00:00
-- url     : https://prove2.me/theorems/9c1f90c6-4317-474e-9ca7-c4d977b52ac1
-- title:
--   Mem Stabilizer Iff
-- statement:
--   Definitions and structural lemmas for Mem Stabilizer Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStabilizerIff.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.MassConj
@[ext]
structure ConjPair (H X : Type) where

  elt : H

  pt : X
variable {H X : Type} [Group H] [MulAction H X]
instance : MulAction H (ConjPair H X) where
  smul δ p := ⟨δ * p.elt * δ⁻¹, δ • p.pt⟩
  one_smul p := by
    show ConjPair.mk _ _ = p
    ext <;> simp
  mul_smul δ ε p := by
    show ConjPair.mk (δ * ε * p.elt * (δ * ε)⁻¹) ((δ * ε) • p.pt) =
      ConjPair.mk (δ * (ε * p.elt * ε⁻¹) * δ⁻¹) (δ • ε • p.pt)
    ext
    · simp only; group
    · exact mul_smul δ ε p.pt
end GlobalTheory.MassConj


