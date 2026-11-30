-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.twist_variable_weighted_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:41.773589+00:00
-- url     : https://prove2.me/submissions/55b9b7f5-b2fe-4a21-8e6f-fae8aa33371c

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (v : ι × Fin n) : IsWeightedHomogeneous letterWeight (twistSub (R := R) LL S j (X v)) (letterWeight v) := by
  unfold twistSub
  rw [eval₂Hom_X']
  split_ifs
  · apply IsWeightedHomogeneous.sum
    intro b _
    have h := (isWeightedHomogeneous_C (letterWeight (ι := ι) (n := n)) (twistMat R n j 1 b v.2)).mul
      (isWeightedHomogeneous_X (GLLaurent R n) (letterWeight (ι := ι) (n := n)) (v.1, b))
    rw [zero_add] at h
    exact h
  · apply IsWeightedHomogeneous.sum
    intro b _
    have h := (isWeightedHomogeneous_C (letterWeight (ι := ι) (n := n)) (twistMat R n j (-1) v.2 b)).mul
      (isWeightedHomogeneous_X (GLLaurent R n) (letterWeight (ι := ι) (n := n)) (v.1, b))
    rw [zero_add] at h
    exact h
  · exact isWeightedHomogeneous_X _ _ _
end Formalism.MainNotions.G.WittFrameLocaliserOrders
