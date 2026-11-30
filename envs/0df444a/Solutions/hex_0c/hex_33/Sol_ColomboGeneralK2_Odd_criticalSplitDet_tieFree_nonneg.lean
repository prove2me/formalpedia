-- Prove2me | solution 1 for ColomboGeneralK2.Odd.criticalSplitDet_tieFree_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:22.235137+00:00
-- url     : https://prove2.me/submissions/73bd216d-2440-4d8b-a4cd-b1424d69cc5a

import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_01.hex_d3.Def_ColomboGeneralK2_OddCriticalTieFree
import Theorems.hex_60.hex_ae.Thm_ColomboGeneralK2_Odd_det_mul_cauchyBinet
import Theorems.hex_80.hex_90.Thm_ColomboGeneralK2_Odd_bsplineCollocation_maximalMinor_nonneg
import Theorems.hex_7e.hex_0d.Thm_ColomboGeneralK2_Odd_criticalSplit_marsden_factorization
import Theorems.hex_7b.hex_3a.Thm_ColomboGeneralK2_Odd_twoFanCoefficientMatrix_tn


set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (x : Fin (2 * m) → ℝ) (hx : StrictMono x)
    (hinside : SamplesInsideAnchors D x) :
    0 ≤ splitDet (m - 2) x D.s D.u := by
  unfold splitDet
  have hfactor := criticalSplit_marsden_factorization D hm x hinside
  rw [hfactor]
  rw [det_mul_cauchyBinet]
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (bsplineCollocation_maximalMinor_nonneg D hm x hx hinside e)
    (twoFanCoefficientMatrix_tn D (2 * m) e (OrderEmbedding.id _))
end ColomboGeneralK2.Odd
