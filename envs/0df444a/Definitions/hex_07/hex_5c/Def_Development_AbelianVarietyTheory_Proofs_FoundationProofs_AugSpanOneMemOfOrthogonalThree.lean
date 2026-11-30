-- Prove2me | Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThree
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:19:52.816058+00:00
-- url     : https://prove2.me/theorems/075c373c-916b-5a85-8ffc-cd0acefa272c
-- title:
--   Aug Span One Mem Of Orthogonal Three
-- statement:
--   Definitions and structural lemmas for Aug Span One Mem Of Orthogonal Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AugSpanOneMemOfOrthogonalThree.lean

import Mathlib
import Definitions.hex_81.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationSpanEqIdOnIrreducibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
namespace GlobalTheory.AugCore
variable {K : Type} [Field K] {Γ : Type} [Group Γ] {m : ℕ}
abbrev augSpan (S : Γ →* Matrix (Fin m) (Fin m) K) : Submodule K (Matrix (Fin m) (Fin m) K) :=
  Submodule.span K (Set.range fun g => S g - 1)
def Stable (S : Γ →* Matrix (Fin m) (Fin m) K) (P : Submodule K (Fin m → K)) : Prop :=
  ∀ g, ∀ v ∈ P, S g *ᵥ v ∈ P
def Good (S : Γ →* Matrix (Fin m) (Fin m) K) (P : Submodule K (Fin m → K)) : Prop :=
  ∃ T ∈ augSpan S, ∀ v ∈ P, T *ᵥ v = v
end GlobalTheory.AugCore
namespace GlobalTheory.AugCore
variable {K : Type} [Field K] {Γ : Type} [Group Γ]
end GlobalTheory.AugCore


