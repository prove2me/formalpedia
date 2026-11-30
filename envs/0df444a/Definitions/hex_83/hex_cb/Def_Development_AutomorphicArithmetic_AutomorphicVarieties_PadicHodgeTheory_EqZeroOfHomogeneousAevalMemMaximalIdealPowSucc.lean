-- Prove2me | Definitions.hex_83.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_EqZeroOfHomogeneousAevalMemMaximalIdealPowSucc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_EqZeroOfHomogeneousAevalMemMaximalIdealPowSucc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:00.726825+00:00
-- url     : https://prove2.me/theorems/83cbd898-ce89-4751-bf24-b9936916d51f
-- title:
--   Eq Zero Of Homogeneous Aeval Mem Maximal Ideal Pow Succ
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Homogeneous Aeval Mem Maximal Ideal Pow Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/EqZeroOfHomogeneousAevalMemMaximalIdealPowSucc.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
def Cg {A : Type} [CommRing A] (I : Ideal A) (k : ℕ) (a b : A) : Prop :=
  b ∈ I ^ k ∧ a - b ∈ I ^ (k + 1)


