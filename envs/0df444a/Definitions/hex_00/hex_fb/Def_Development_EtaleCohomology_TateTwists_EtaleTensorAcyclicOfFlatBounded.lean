-- Prove2me | Definitions.hex_00.hex_fb.Def_Development_EtaleCohomology_TateTwists_EtaleTensorAcyclicOfFlatBounded
-- name    : Development_EtaleCohomology_TateTwists_EtaleTensorAcyclicOfFlatBounded
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:21.642509+00:00
-- url     : https://prove2.me/theorems/00fb0520-7150-5abb-aa85-6bf9df827cb6
-- title:
--   Etale Tensor Acyclic Of Flat Bounded
-- statement:
--   Definitions and structural lemmas for Etale Tensor Acyclic Of Flat Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorAcyclicOfFlatBounded.lean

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
def LateralTheory.EtaleFoundations.EtaleTensorAcyclicOfFlatBounded : Prop :=
  ∀ (R : Type) [CommRing R] {C J T : Cx R} (a b : ℤ) [C.IsStrictlyGE a] [J.IsStrictlyGE b] (τ : Pair C J T), τ.IsTensor → (∀ t, FlatS (J.X t)) → C.Acyclic → T.Acyclic


