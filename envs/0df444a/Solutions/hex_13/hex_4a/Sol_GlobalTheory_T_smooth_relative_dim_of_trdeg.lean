-- Prove2me | solution 1 for GlobalTheory.T.smooth_relative_dim_of_trdeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:14.32702+00:00
-- url     : https://prove2.me/submissions/df295e8b-5923-4704-abe6-023af8b8fc92

import Mathlib
import Definitions.hex_a3.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRelativeDimOfTrdeg
import Mathlib
import Definitions.hex_f4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRelativeDimOfTrdegStatement
import Theorems.hex_04.hex_d4.Thm_GlobalTheory_RelDimFibCrit_smoothOfRelativeDimension_of_trdeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X S : Scheme.{0}} (f : X ⟶ S) (n : ℕ), Smooth f →
    (∀ x : X, (∀ x' : X, f x' = f x → x' ⤳ x → x' = x) →
      @Algebra.trdeg (S.residueField (f x)) (X.residueField x) _ _ (f.residueFieldMap x).hom.toAlgebra = n) →
    SmoothOfRelativeDimension n f := by
  first | exact @GlobalTheory.RelDimFibCrit.smoothOfRelativeDimension_of_trdeg | exact GlobalTheory.RelDimFibCrit.smoothOfRelativeDimension_of_trdeg | (intros; apply GlobalTheory.RelDimFibCrit.smoothOfRelativeDimension_of_trdeg <;> assumption)
end _root_.GlobalTheory.T
