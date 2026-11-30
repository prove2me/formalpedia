-- Prove2me | Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusSurjectiveModPrimeCyclotomicKummerTower
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusSurjectiveModPrimeCyclotomicKummerTower
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:43:46.083896+00:00
-- url     : https://prove2.me/theorems/33defb37-282b-499b-a2b7-1c9d57a47579
-- title:
--   Frobenius Surjective Mod Prime Cyclotomic Kummer Tower
-- statement:
--   Definitions and structural lemmas for Frobenius Surjective Mod Prime Cyclotomic Kummer Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusSurjectiveModPrimeCyclotomicKummerTower.lean

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_68.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PAdicCompletionLaurentEqSumPthPowersModPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
namespace GlobalTheory.K5
def IsPowModP {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (p : ℕ)
    (x : A) : Prop :=
  ∃ y ∈ S, ∃ z ∈ S, x = y ^ p + (p : A) * z
section Closure
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) {p : ℕ}
end Closure
end GlobalTheory.K5


