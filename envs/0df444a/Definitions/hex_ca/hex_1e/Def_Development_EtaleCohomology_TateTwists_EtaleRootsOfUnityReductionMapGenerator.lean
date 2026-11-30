-- Prove2me | Definitions.hex_ca.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityReductionMapGenerator
-- name    : Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityReductionMapGenerator
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:11:42.642277+00:00
-- url     : https://prove2.me/theorems/ca1ef9c5-7cad-56b6-bfa1-c1bcf28e963f
-- title:
--   Etale Roots Of Unity Reduction Map Generator
-- statement:
--   Definitions and structural lemmas for Etale Roots Of Unity Reduction Map Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleRootsOfUnityReductionMapGenerator.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
def LateralTheory.EtaleFoundations.EtaleRootsOfUnityReductionMapGenerator : Prop :=
  ∀ (Q q : ℕ) [NeZero Q] [NeZero q], q ∣ Q → ∀ (i : ℤ) (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)) (ξ : Prim q Γ(U, ⊤)), ξ.1 = ζ.1 ^ (Q / q) → (redMap Q q i).app U 0 (resGen i ζ) = resGen i ξ


