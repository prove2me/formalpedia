-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.semanticFamily_hasEventualRelativeDistanceAtLeast_of_partiteMixingBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T12:25:55.317205+00:00
-- url     : https://prove2.me/submissions/101a236d-fe57-4be7-b111-cc2f0ef2f1c6

import Definitions.hex_e0.hex_0b.Def_QEC_Coding_ExpanderCodes_TannerPairExistence
import Definitions.hex_6f.hex_e8.Def_QEC_Coding_QLDPC_AsymptoticallyGoodFamily
import Definitions.hex_d0.hex_18.Def_QEC_Coding_ExpanderCodes_TannerFamily
import Theorems.hex_34.hex_65.Thm_QEC_Coding_TannerLiftedProduct_canonicalRadius_partiteDensity
import Theorems.hex_47.hex_d5.Thm_QEC_Coding_TannerLiftedProduct_canonicalRelativeDistance_mul_blockLength_le
import Theorems.hex_ba.hex_09.Thm_QEC_Coding_TannerLiftedProduct_semanticFamily_hasEventualRelativeDistanceAtLeast_of_doubleCoverExpansion
import Theorems.hex_46.hex_c3.Thm_QEC_Coding_TannerLiftedProduct_rightDoubleCoverGraph_expanding_of_partiteMixingBound


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
universe u
variable {A F W R R' : Type u} {G : A → Type u}
variable [Field F] [Fintype F]
variable [Fintype W] [DecidableEq W]
variable [Fintype R] [DecidableEq R]
variable [Fintype R'] [DecidableEq R']
variable [∀ a, Group (G a)] [∀ a, Fintype (G a)]
variable [∀ a, DecidableEq (G a)]
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4063ed27f1_34
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4063ed27f1_35
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (label : ∀ a, W → G a) (h : Matrix R W F) (h' : Matrix R' W F)
    (hW : 0 < Fintype.card W)
    (hGroupCofinal : ∀ N : Nat, ∃ a : A, N ≤ Fintype.card (G a))
    (hRank : h.rank = Fintype.card R)
    (h'Rank : h'.rank = Fintype.card R')
    (d m s : Nat) (beta : ℝ)
    (hProductExpand : ProductExpansion.ProductExpanding h
      (ProductExpansion.generatorImageParityCheck h') s (2 * m) beta)
    (hProductExpandReverse : ProductExpansion.ProductExpanding h'
      (ProductExpansion.generatorImageParityCheck h) s (2 * m) beta)
    (hDistance : ∀ x : Word F W,
      x ∈ (ProductExpansion.parityCheckCode h).carrier → x ≠ 0 →
      d ≤ HammingWeight x)
    (hDistanceReverse : ∀ x : Word F W,
      x ∈ (ProductExpansion.parityCheckCode h').carrier → x ≠ 0 →
      d ≤ HammingWeight x)
    (hLength : d ≤ Fintype.card W)
    (hTwo : 2 ≤ Fintype.card W) (hFour : 4 ≤ d)
    (hDistanceScale : 4 * m ≤ d)
    (hRectangleScale : 4 * s ≤ m * d)
    (hBudget : 4 * (m : ℝ) + 2 ≤ beta * Fintype.card W)
    (spectral : ℝ) (hSpectralNonnegative : 0 ≤ spectral)
    (hMixing : ∀ a, HasPartiteExpanderMixingBound
      (rightDoubleCoverGraph (label a)) (Fintype.card W) spectral)
    (hVerticalThreshold : (2 * m : ℝ) + (spectral + 1) ≤ d)
    (hEdgeThreshold : 2 * (2 * (spectral + 1)) ≤ m)
    (hFaceThreshold :
      2 * (((Nat.log 2 (2 * Fintype.card W) + 1 : Nat) : ℝ) *
        (8 * (spectral + 1) ^ 2)) ≤ s)
    (rate : ℝ) (hRatePositive : 0 < rate)
    (hRatio :
      2 * ((Fintype.card R : ℝ) + Fintype.card R') * Fintype.card W ≤
        (1 - rate) *
          ((Fintype.card W : ℝ) ^ 2 +
            4 * Fintype.card R * Fintype.card R')) :
    QEC.QLDPC.HasEventualRelativeDistanceAtLeast
      (semanticFamily label h h' hW hGroupCofinal)
      (canonicalRelativeDistance (W := W) (R := R) (R' := R')) := by
  apply semanticFamily_hasEventualRelativeDistanceAtLeast_of_doubleCoverExpansion
    label h h' hW hGroupCofinal hRank h'Rank
    d m s beta hProductExpand hProductExpandReverse hDistance hDistanceReverse
    hLength hTwo hFour hDistanceScale hRectangleScale hBudget
    (canonicalRadius (W := W) (G := G)) (spectral + 1)
  · linarith
  · intro a
    exact rightDoubleCoverGraph_expanding_of_partiteMixingBound
      (label a) (canonicalRadius (W := W) (G := G) a) spectral 1
      (hMixing a) (canonicalRadius_partiteDensity a)
  · exact hVerticalThreshold
  · exact hEdgeThreshold
  · exact hFaceThreshold
  · exact hRatePositive
  · exact hRatio
  · intro a
    exact canonicalRelativeDistance_mul_blockLength_le
      a (label a) h h' hW
end QEC.Coding.TannerLiftedProduct
