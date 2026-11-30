-- Prove2me | Definitions.hex_46.hex_d3.Def_Development_EtaleCohomology_TateTwists_EtaleMayerVietorisChainsShortExact
-- name    : Development_EtaleCohomology_TateTwists_EtaleMayerVietorisChainsShortExact
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:50.828429+00:00
-- url     : https://prove2.me/theorems/46d31225-9ab0-5b2f-858e-38445b3ca01c
-- title:
--   Etale Mayer Vietoris Chains Short Exact
-- statement:
--   Definitions and structural lemmas for Etale Mayer Vietoris Chains Short Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleMayerVietorisChainsShortExact.lean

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
def LateralTheory.EtaleFoundations.EtaleMayerVietorisChainsShortExact : Prop :=
  ∀ (R : Type) [CommRing R] {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E), Cover2 R f g → ∃ w, (ShortComplex.mk (biprod.lift ((chains R).map (pullback.fst f g)) (-(chains R).map (pullback.snd f g))) (biprod.desc ((chains R).map f) ((chains R).map g)) w).ShortExact


