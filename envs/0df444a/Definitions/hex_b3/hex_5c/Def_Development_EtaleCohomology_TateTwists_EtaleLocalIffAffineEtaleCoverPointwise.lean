-- Prove2me | Definitions.hex_b3.hex_5c.Def_Development_EtaleCohomology_TateTwists_EtaleLocalIffAffineEtaleCoverPointwise
-- name    : Development_EtaleCohomology_TateTwists_EtaleLocalIffAffineEtaleCoverPointwise
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:18.984078+00:00
-- url     : https://prove2.me/theorems/b35c190d-dab4-57e9-a641-e7bfbf6dcf26
-- title:
--   Etale Local Iff Affine Etale Cover Pointwise
-- statement:
--   Definitions and structural lemmas for Etale Local Iff Affine Etale Cover Pointwise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocalIffAffineEtaleCoverPointwise.lean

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
def LateralTheory.EtaleFoundations.EtaleLocalIffAffineEtaleCoverPointwise : Prop :=
  ∀ (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop), (∀ (V W : Scheme.{0}) (g : V ⟶ U) (k : W ⟶ V), P V g → P W (k ≫ g)) → (Loc U P ↔ ∀ x : U, ∃ (V : Scheme.{0}) (g : V ⟶ U), IsAffine V ∧ Etale g ∧ x ∈ Set.range g ∧ P V g)


