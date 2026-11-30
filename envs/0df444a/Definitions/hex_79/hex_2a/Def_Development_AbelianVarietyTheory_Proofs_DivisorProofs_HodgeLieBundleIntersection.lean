-- Prove2me | Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieBundleIntersection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieBundleIntersection
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:14.087553+00:00
-- url     : https://prove2.me/theorems/792abacd-55d3-4c0d-8ba0-33fefbbde5c2
-- title:
--   Hodge Lie Bundle Intersection
-- statement:
--   Definitions and structural lemmas for Hodge Lie Bundle Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLieBundleIntersection.lean

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
import Definitions.hex_de.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
namespace GlobalTheory.PtFib
open MulAction GlobalTheory.MassConj
def ConjTgt (H : Type) [Group H] (_K : Subgroup H) : Type := H
variable {H X : Type} [Group H] [MulAction H X]
def ConjTgt.val {K : Subgroup H} (γ : ConjTgt H K) : H := γ
instance (K : Subgroup H) : MulAction K (ConjTgt H K) where
  smul k γ := ((k : H) * (show H from γ) * (k : H)⁻¹ : H)
  one_smul := by
    show ∀ γ : H, (1 : H) * γ * (1 : H)⁻¹ = γ
    intro γ; group
  mul_smul k l := by
    show ∀ γ : H, ((k : H) * l) * γ * ((k : H) * l)⁻¹ = (k : H) * ((l : H) * γ * (l : H)⁻¹) * (k : H)⁻¹
    intro γ; group
end GlobalTheory.PtFib
namespace GlobalTheory.PtFib
open MulAction GlobalTheory.MassConj
variable {H X : Type} [Group H] [MulAction H X]
end GlobalTheory.PtFib


