-- Prove2me | solution 1 for OAI.MixedCrossSeparation.coefficient_cancel_univ_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T09:31:18.498871+00:00
-- url     : https://prove2.me/submissions/8f4d5c06-fe0c-4b9e-992e-4d70c8357632

import Definitions.hex_b0.hex_30.Def_OAI_NumberTheory_DirichletL_GaussSum_RayCharacters
import Definitions.hex_96.hex_a8.Def_OAI_NumberTheory_DirichletL_QuadraticSieve_CoefficientCancellation
import Theorems.hex_92.hex_92.Thm_OAI_MixedCrossSeparation_local_coefficient_cancel
import Theorems.hex_74.hex_23.Thm_OAI_MixedCrossSeparation_canonicalProductG_crt
import Theorems.hex_81.hex_34.Thm_OAI_MixedCrossSeparation_convertedColumnBlock_univ
import Theorems.hex_71.hex_14.Thm_OAI_ActualEisensteinCubic_principalSexticRow_mk
import Theorems.hex_fa.hex_0f.Thm_OAI_EisensteinSchwartzPoisson_halfEulerIterateCLM_apply
import Theorems.hex_82.hex_dc.Thm_OAI_EisensteinSchwartzPoisson_paperFourierRayCLM_apply
import Theorems.hex_8e.hex_96.Thm_OAI_EisensteinSchwartzPoisson_paperRealRayCLM_apply
import Theorems.hex_88.hex_ab.Thm_OAI_EisensteinSchwartzPoisson_verticalSlice_apply
import Theorems.hex_26.hex_ce.Thm_OAI_FiniteGaussPhase_canonicalCrossFactor_pow_six
import Theorems.hex_4d.hex_0a.Thm_OAI_FiniteGaussPhase_canonicalProductCoefficient_crt
import Theorems.hex_fc.hex_60.Thm_OAI_FiniteGaussPhase_productElementCRT_mk
import Theorems.hex_55.hex_4d.Thm_OAI_FiniteRayExpansion_zeroExtendUnits_nonunit
import Theorems.hex_59.hex_50.Thm_OAI_FiniteRayExpansion_zeroExtendUnits_unit
import Theorems.hex_e5.hex_86.Thm_OAI_IdealGaussCRT_quotientProdEquivPi_mk
import Theorems.hex_41.hex_5c.Thm_OAI_IdealGaussCRT_traceProdChar_mk
import Theorems.hex_21.hex_f9.Thm_OAI_LocalLogFourier_positiveLogProfile_apply
import Theorems.hex_e1.hex_29.Thm_OAI_QuadraticGaussRay_residueQuotientFour_mk
attribute [local simp] OAI.ActualEisensteinCubic.principalSexticRow_mk
attribute [local simp] OAI.EisensteinSchwartzPoisson.halfEulerIterateCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.paperFourierRayCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.paperRealRayCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.verticalSlice_apply
attribute [local simp] OAI.FiniteGaussPhase.productElementCRT_mk
attribute [local simp] OAI.FiniteRayExpansion.zeroExtendUnits_nonunit
attribute [local simp] OAI.FiniteRayExpansion.zeroExtendUnits_unit
attribute [local simp] OAI.IdealGaussCRT.quotientProdEquivPi_mk
attribute [local simp] OAI.IdealGaussCRT.traceProdChar_mk
attribute [local simp] OAI.LocalLogFourier.positiveLogProfile_apply
attribute [local simp] OAI.QuadraticGaussRay.residueQuotientFour_mk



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
open scoped BigOperators Classical
open OAI.MixedCrossSeparation
open ActualEisensteinCubic ConcreteTraceCRT FiniteGaussPhase MixedGaussConversion
namespace OAI.MixedCrossSeparation
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) :
    star (canonicalProductCoefficient p hp hcop hg) * convertedColumnBlock p hp hg Finset.univ true =
      (∏ i, canonicalSextic (Ideal.span {p i}) (hg i)
        (Ideal.Quotient.mk (Ideal.span {p i}) (-1 : O))) * star (canonicalProductG p hp hcop hg) := by
  let C := canonicalCrossFactor p hg
  have hC6 : C ^ 6 = 1 := canonicalCrossFactor_pow_six p hcop hg
  have hCn : ‖C‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hC6 (by decide)
  have hCC : C * star C = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj', hCn]
    norm_num
  have hC3 : star C ^ 3 = C ^ 3 := by
    have hh : (C ^ 3) ^ 2 = 1 := by simpa only [← pow_mul] using hC6
    rw [← star_pow]
    rcases (sq_eq_one_iff).mp hh with h | h <;> simp [h]
  rw [canonicalProductCoefficient_crt, convertedColumnBlock_univ, canonicalProductG_crt]
  change star (C ^ 2 * ∏ i, localCoefficient (p i) (hp i) (hg i)) *
      (C ^ 5 * ∏ i, convertedLocal (p i) (hp i) (hg i) true) =
        _ * star (C ^ 3 * ∏ i, localG (p i) (hp i) (hg i))
  simp only [star_mul, star_pow, star_prod, hC3]
  calc
    _ = (C * star C) ^ 2 * C ^ 3 * ∏ i,
        star (localCoefficient (p i) (hp i) (hg i)) * convertedLocal (p i) (hp i) (hg i) true := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = C ^ 3 * ∏ i,
        canonicalSextic (Ideal.span {p i}) (hg i)
          (Ideal.Quotient.mk (Ideal.span {p i}) (-1 : O)) * star (localG (p i) (hp i) (hg i)) := by
      rw [hCC, one_pow, one_mul]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => (local_coefficient_cancel (p i) (hp i) (hg i) (hc i) (hpr i)).2)
    _ = _ := by rw [Finset.prod_mul_distrib]; ring
end OAI.MixedCrossSeparation
