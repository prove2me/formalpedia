-- Prove2me | solution 1 for Formalism.CountingSumsFrames.weylDim_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T23:19:19.368482+00:00
-- url     : https://prove2.me/submissions/a8ec924d-32a3-4247-b6b2-579ee10f8181

import Definitions.hex_a1.hex_e9.Def_Formalism_PolynomialDimension_DigitClassSize
import Definitions.hex_b4.hex_f6.Def_Formalism_PolynomialDimension_MultinomialDepth_WeylDimPosOfAntitone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Finset
open Formalism Formalism.CountingSumsFrames
namespace Formalism.CountingSumsFrames
theorem _root_.solution (m : ℕ) : weylDim m (fun _ => (0 : ℤ)) = 1 := by
  unfold weylDim
  apply Finset.prod_eq_one; intro i _
  apply Finset.prod_eq_one; intro j _
  split_ifs with h
  · have : ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ) ≠ 0 := by
      have : (i : ℕ) < (j : ℕ) := h
      have : ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    simp [this]
  · rfl
end Formalism.CountingSumsFrames
