-- Prove2me | solution 1 for UpperTheory.Esk.HyperbolicKappaLemmas.p4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:14:30.852436+00:00
-- url     : https://prove2.me/submissions/a8df6f86-aecf-406d-bb88-82a3ccd01d74

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_75.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicKappaPropertiesProof
import Theorems.hex_9f.hex_eb.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_nsq
import Theorems.hex_12.hex_8d.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_pos_den
import Theorems.hex_7f.hex_c8.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_kap_of
import Theorems.hex_38.hex_b5.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_kap_of_not

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicKappaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.HyperbolicKappaLemmas
theorem _root_.solution (z w : P) : kap z w * |w.1.im| ≤ 4 * |z.1.im| := by
  by_cases h : 0 < z.1.im * w.1.im
  · rw [kap_of h, div_mul_eq_mul_div, div_le_iff₀ (pos_den h), nsq]
    rcases lt_or_gt_of_ne w.2 with hw | hw
    · have hz : z.1.im < 0 := by nlinarith [h, hw]
      rw [abs_of_neg hw, abs_of_neg hz]
      nlinarith [mul_nonneg (neg_nonneg.mpr hz.le) (sq_nonneg (z.1.re - w.1.re)),
        mul_nonneg (neg_nonneg.mpr hz.le) (sq_nonneg z.1.im),
        mul_nonneg (sq_nonneg z.1.im) (neg_nonneg.mpr hw.le)]
    · have hz : 0 < z.1.im := by nlinarith [h, hw]
      rw [abs_of_pos hw, abs_of_pos hz]
      nlinarith [mul_nonneg hz.le (sq_nonneg (z.1.re - w.1.re)), mul_nonneg hz.le (sq_nonneg z.1.im),
        mul_nonneg (sq_nonneg z.1.im) hw.le]
  · rw [kap_of_not h, zero_mul]
    positivity
end UpperTheory.Esk.HyperbolicKappaLemmas
