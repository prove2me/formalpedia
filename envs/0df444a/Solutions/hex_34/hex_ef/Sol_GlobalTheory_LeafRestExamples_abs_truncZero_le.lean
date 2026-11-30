-- Prove2me | solution 1 for GlobalTheory.LeafRestExamples.abs_truncZero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:21.379137+00:00
-- url     : https://prove2.me/submissions/ea856307-0157-42f0-bf18-c3f7f12f4cef

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.L2.Indef Formalism.L2.Indef.Tree
noncomputable section
open GlobalTheory GlobalTheory.LeafRestExamples
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}
namespace GlobalTheory.LeafRestExamples
theorem _root_.solution (y : ℝ) (a : ℤ) :
    |(truncZero y : ℝ)| ≤ |y| ∧ |((a + truncZero y : ℤ) : ℝ)| ≤ |(a : ℝ) + y| + |y| := by
  have key : |(truncZero y : ℝ)| ≤ |y| ∧ |(truncZero y : ℝ) - y| ≤ |y| := by
    unfold truncZero
    split_ifs with h
    · have h1 := Int.floor_le y
      have h2 : (0 : ℝ) ≤ (⌊y⌋ : ℤ) := by exact_mod_cast Int.floor_nonneg.mpr h
      rw [abs_of_nonneg h, abs_of_nonneg h2, abs_of_nonpos (by linarith)]
      constructor <;> linarith
    · push Not at h
      have h1 := Int.le_ceil y
      have h2 : ((⌈y⌉ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_nonpos.mpr h.le
      rw [abs_of_neg h, abs_of_nonpos h2, abs_of_nonneg (by linarith)]
      constructor <;> linarith
  refine ⟨key.1, ?_⟩
  push_cast
  calc |(a : ℝ) + truncZero y| = |((a : ℝ) + y) + (truncZero y - y)| := by ring_nf
    _ ≤ |(a : ℝ) + y| + |(truncZero y : ℝ) - y| := abs_add_le _ _
    _ ≤ _ := by linarith [key.2]
end GlobalTheory.LeafRestExamples
