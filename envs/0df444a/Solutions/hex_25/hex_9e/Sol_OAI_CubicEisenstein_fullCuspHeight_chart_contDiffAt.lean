-- Prove2me | solution 1 for OAI.CubicEisenstein.fullCuspHeight_chart_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T11:32:08.615535+00:00
-- url     : https://prove2.me/submissions/85e973e7-04aa-4baa-ad51-938ac7f3a4b6

import Definitions.hex_dc.hex_ff.Def_OAI_NumberTheory_DirichletL_GaussSum_ReflectedBranches
import Definitions.hex_29.hex_e1.Def_OAI_NumberTheory_DirichletL_Eisenstein_CuspHeight
import Theorems.hex_d0.hex_06.Thm_OAI_CubicEisenstein_hyperbolicSpatialChart_target_positive
import Theorems.hex_73.hex_0e.Thm_OAI_CubicEisenstein_mobiusSpatial_contDiffAt
import Theorems.hex_3c.hex_53.Thm_OAI_CubicEisenstein_mobiusSpatial_coordinates


set_option autoImplicit false
open OAI
noncomputable section
open OAI.CubicEisenstein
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
open Filter MeasureTheory
open scoped BigOperators Classical Topology ContDiff Manifold MatrixGroups
namespace OAI.CubicEisenstein
theorem _root_.solution (x : FullCuspClasses) (p : SpatialCoordinates)
    (hp : p∈hyperbolicSpatialChart.target) :
    ContDiffAt ℝ ∞ (fun q => fullCuspHeight x (hyperbolicSpatialChart.symm q)) p := by
  induction x using Quotient.inductionOn with
  | _ M =>
    have hh : ContDiffAt ℝ ∞ (fun q => mobiusSpatial (integralComplexMatrix M) q 2) p :=
      (contDiff_apply ℝ ℝ 2).contDiffAt.comp p
        (mobiusSpatial_contDiffAt _ p (hyperbolicSpatialChart_target_positive hp))
    apply hh.congr_of_eventuallyEq
    filter_upwards [hyperbolicSpatialChart.open_target.mem_nhds hp] with q hq
    rw [hyperbolicSpatialChart_symm_eq hq]
    exact congrArg (fun r : SpatialCoordinates => r 2)
      (mobiusSpatial_coordinates (integralComplexMatrix M) q
        (hyperbolicSpatialChart_target_positive hq))
end OAI.CubicEisenstein
