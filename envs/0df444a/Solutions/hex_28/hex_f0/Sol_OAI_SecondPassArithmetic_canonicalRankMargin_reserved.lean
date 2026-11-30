-- Prove2me | solution 1 for OAI.SecondPassArithmetic.canonicalRankMargin_reserved
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T12:37:15.703517+00:00
-- url     : https://prove2.me/submissions/aec03082-ccd9-435e-9d51-a0a30ad88e1c

import Definitions.hex_b3.hex_eb.Def_OAI_NumberTheory_DirichletL_RowCompletion_PolynomialHeight
import Definitions.hex_5d.hex_04.Def_OAI_NumberTheory_DirichletL_CubicSieve_DensityBudgets
import Definitions.hex_83.hex_61.Def_OAI_NumberTheory_DirichletL_CubicSieve_RankMargins
import Theorems.hex_e4.hex_49.Thm_OAI_SecondPassArithmetic_canonicalRankMargin_le
import Theorems.hex_39.hex_6b.Thm_OAI_SecondPassArithmetic_canonicalRankMargin_lower


set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
open OAI.SecondPassArithmetic
namespace OAI.SecondPassArithmetic
theorem _root_.solution (η : ℝ) (hη : 0≤η)
    (hbudget : 3000*η≤(1:ℝ)/40) (r : ℕ) :
    (1:ℝ)/40≤canonicalRankMargin ((1:ℝ)/20) η r ∧
    canonicalRankMargin ((1:ℝ)/20) η r≤(1:ℝ)/20 := by
  constructor
  · exact (by linarith : (1:ℝ)/40≤(1:ℝ)/20-3000*η).trans
      (canonicalRankMargin_lower _ η hη r)
  · exact canonicalRankMargin_le _ η hη r
end OAI.SecondPassArithmetic
