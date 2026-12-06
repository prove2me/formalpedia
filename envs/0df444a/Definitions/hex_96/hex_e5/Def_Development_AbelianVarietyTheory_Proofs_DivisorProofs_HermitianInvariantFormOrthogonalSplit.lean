-- Prove2me | Definitions.hex_96.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianInvariantFormOrthogonalSplit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianInvariantFormOrthogonalSplit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:10:13.731564+00:00
-- url     : https://prove2.me/theorems/96e5f82a-8291-512d-80ea-fdafc549452a
-- title:
--   Hermitian Invariant Form Orthogonal Split
-- statement:
--   Definitions and structural lemmas for Hermitian Invariant Form Orthogonal Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianInvariantFormOrthogonalSplit.lean

import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
noncomputable section
namespace GlobalTheory.StableMinFix
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
def fixImg (ρ : G →* Module.End ℂ V) (B : V → V → ℂ) (K₀ : Subgroup G) (s : Finset V) (Z : Submodule ℂ V) :
    Submodule ℂ (s → ℂ) :=
  Submodule.span ℂ ((fun z (i : s) => B z i) '' {z | z ∈ Z ∧ ∀ k ∈ K₀, ρ k z = z})
end GlobalTheory.StableMinFix
end


