-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.lg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:19:48.313127+00:00
-- url     : https://prove2.me/submissions/7c320d8d-b9b1-4a61-8ca4-0cc2c446daab

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_9e.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ValuationLambdaFieldProperties
import Theorems.hex_7f.hex_58.Thm_Formalism_MainNotions_SelectionLemmas_Pf_valuation_lambda_field_properties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable (D : Formalism.BasicNotions.D7) (hV : Formalism.MainNotions.CovariantDegrees.ValuationsAdditive D) {R : Type} [Field R] {n : ℕ} [NeZero n] (S : Set ℤ)
include hV
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {a b : ℤ} {P Q : MvPolynomial (ℤ × Fin n) R} (hP : lam1S LZ S P ≤ (a : WithBot ℤ))
    (hQ : lam1S LZ S Q ≤ (b : WithBot ℤ)) : lam1S LZ S (P * Q) ≤ ((a + b : ℤ) : WithBot ℤ) := by
  rw [(valuation_lambda_field_properties D hV R ℤ n LZ S P Q).2.2.1, WithBot.coe_add]; exact add_le_add hP hQ
end Formalism.MainNotions.SelectionLemmas.Pf
