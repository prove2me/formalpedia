-- Prove2me | solution 1 for OAI.CubicEisenstein.kernelLocalCorrectedSeed_meromorphicAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T18:25:22.873441+00:00
-- url     : https://prove2.me/submissions/2f78c70e-0a27-43e2-9a6a-3c7f8dc159dc

import Definitions.hex_25.hex_ad.Def_OAI_NumberTheory_DirichletL_RowCompletion_CubicReopening
import Definitions.hex_30.hex_48.Def_OAI_NumberTheory_DirichletL_Eisenstein_MeromorphicResolvent
import Definitions.hex_0c.hex_47.Def_OAI_NumberTheory_DirichletL_Eisenstein_SeedHeight
import Theorems.hex_55.hex_bc.Thm_OAI_CubicEisenstein_kernelLocalSeedL2_entire
import Theorems.hex_fc.hex_f4.Thm_OAI_CubicEisenstein_kernelEisensteinL2Correction_meromorphicAt
import Theorems.hex_d3.hex_c2.Thm_OAI_CubicEisenstein_meromorphicAt_clm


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
open OAI.CubicEisenstein
open Filter MeasureTheory
open scoped BigOperators Classical Topology InnerProductSpace
namespace OAI.CubicEisenstein
theorem _root_.solution (S : Set KernelQuotient) (hS : IsCompact S)
    (a b : ℝ) (ha : 0<a) (hab : a<b) :
    MeromorphicAt (kernelLocalCorrectedSeed S hS a b ha hab) (4/3:ℂ) := by
  exact ((kernelLocalSeedL2_entire S hS a b ha).analyticAt (4/3)).meromorphicAt.add
    (meromorphicAt_clm (kernelMassRestrictionCLM S hS.measurableSet)
      (kernelEisensteinL2Correction_meromorphicAt a b ha hab))
end OAI.CubicEisenstein
