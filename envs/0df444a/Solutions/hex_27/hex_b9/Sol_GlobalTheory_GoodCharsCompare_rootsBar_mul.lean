-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.rootsBar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:25:21.416134+00:00
-- url     : https://prove2.me/submissions/ae97f886-9bd0-4914-bebe-1a280dd17601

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
theorem _root_.solution {f h : (ZMod g)[X]} (hf : f ≠ 0) (hh : h ≠ 0) :
    rootsBar (f * h) = rootsBar f + rootsBar h := by
  rw [rootsBar, rootsBar, rootsBar, Polynomial.map_mul, roots_mul]
  exact mul_ne_zero (Polynomial.map_ne_zero hf) (Polynomial.map_ne_zero hh)
end GlobalTheory.GoodCharsCompare
