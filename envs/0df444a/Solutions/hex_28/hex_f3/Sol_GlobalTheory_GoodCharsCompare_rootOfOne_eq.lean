-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.rootOfOne_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:55:46.427775+00:00
-- url     : https://prove2.me/submissions/77a04473-5eb7-4168-9159-5804c1a0364a

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution (d m : ℕ) : rootOfOne g d m = rootC (g ^ d - 1) ^ m := by
  have : 1 ≤ g ^ d := Nat.one_le_pow _ _ (Fact.out : g.Prime).pos
  rw [rootOfOne, rootC, ← Complex.exp_nat_mul, Nat.cast_sub this]
  congr 1
  push_cast
  ring
end GlobalTheory.GoodCharsCompare
