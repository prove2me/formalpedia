-- Prove2me | Definitions.hex_4c.hex_3b.Def_RNotes_PartII_Chapter03_Entry_3_4_2_Capstone
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_Capstone
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:40:30.563324+00:00
-- url     : https://prove2.me/theorems/4c3bf9b4-ed60-53ab-8baa-f674c1e258e2
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_Capstone
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_Capstone` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_Capstone of the rnote repository at 10f18208.

import Definitions.hex_de.hex_67.Def_RNotes_PartII_Chapter03_Entry_3_4_2_GenericTauCapstone
import Definitions.hex_cc.hex_de.Def_RNotes_PartII_Chapter03_Entry_3_4_2_PrefactorLimit
import Definitions.hex_49.hex_29.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EventualRegularity
import Definitions.hex_c4.hex_46.Def_RNotes_PartII_Chapter03_Entry_3_4_2_ExactCentralCore
import Definitions.hex_c8.hex_af.Def_RNotes_PartII_Chapter03_Entry_3_4_2_NormalizedFour
import Definitions.hex_ab.hex_bd.Def_RNotes_PartII_Chapter03_Entry_3_4_2_NormalizedEight

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: capstone assembly frontier

The capstone connects all pieces:
1. Watson identity at τ=0 (EventualRegularity)
2. Left side → bilateral (EndpointFourNegativeLimit)
3. Centrally normalized right side → `f(a³q⁶,a⁻³)`
4. Exact central core → products (ExactCentralCore)
5. Product identification (this file)

## Architecture

The Watson identity at τ=0:
```text
finiteHomogeneousEightPhiSum(0, N) =
  centeredHomogeneousPrefactor(0, N) × finiteHomogeneousFourPhiSum(0, N)
```

The normalization bridge must be derived directly from the specialized
Watson coefficients.  The previously proposed bridge

**Normalized Watson identity**:
```text
finiteBaileyPrefactorCore342 × finiteRightDeformationSum342 =
  finiteLeftDeformationSum342
```

is not valid for the current exploratory definitions: their endpoint right
terms form the wrong theta family, the proposed prefactor omits a transport
factor, and it substitutes the raw coordinate `(-τ)Q^N` where the normalized
deformation parameter should be fixed at `-τ`.

The replacement bridge in `Entry_3_4_2_ExactCentralCore.lean` uses the literal
quotient of the two central coefficients and the Watson prefactor.  Its right
limit has the reciprocal theta orientation `f(a³q⁶,a⁻³)`, also recorded in
`Entry_3_4_2_ProductTheta.lean`; the exact central-core product then transports
this to the theta orientation printed by Ramanujan.  The finite normalized
identity is already proved.  `ExactCentralCore.lean` now also derives the
positive-radius closed product and proves its limit from the Watson product
package.  `NormalizedFour.lean` proves the literal common-radius correction
decomposition and its dominated-convergence limit
```text
(a q)/(1-a q) * normalizedEndpointFourSum342(N)
  -> firstSeries - secondSeries.
```
`NormalizedEight.lean` supplies the centrally normalized `8phi7` Tannery
limit.  This file completes the final Jacobi product conversion:
```text
bilateral = centralCoreLimit × centeredThetaLimit
         = sourceNumerator / sourceProductDenominator
```
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open Filter Topology

/-! ## Finite deformation sums -/

/-- The complete finite right deformation sum at the endpoint for Entry 3.4.2.
This is the sum of right deformation terms × corrections over the bilateral
range `{-N, ..., N}`. -/
noncomputable def finiteRightDeformationSum342
    (a q : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1),
      rightDeformationTerm342 a q 0 n *
        cauchyRightPositiveCorrection342 a q N n) +
    ∑ r ∈ Finset.range N,
      rightNegativeDeformationTerm342 a q 0 (r + 1) *
        cauchyRightNegativeCorrection342 a q N (r + 1)

/-! ## Exact normalized Watson bridge and its limit -/

/-- The endpoint Watson prefactor is nonzero on the same two-sided product
locus used by the central normalization. -/
theorem centeredHomogeneousPrefactor_zero_ne_zero_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    centeredHomogeneousPrefactor a q 0 N ≠ 0 := by
  cases N with
  | zero =>
      rw [centeredHomogeneousPrefactor_zero_radius]
      norm_num
  | succ N =>
      have hreg := centralCoreFiniteAdmissible342_of_products_succ
        ha hq hqn hprod N
      rw [centeredHomogeneousPrefactor_at_zero]
      dsimp only [CentralCoreFiniteAdmissible342] at hreg
      rcases hreg with
        ⟨_h₁, _h₂, _h₃, _h₄, _h₅, _h₆, _h₇, _h₈, _h₉,
          hnum, hden, _h₁₂, _h₁₃, _h₁₄⟩
      exact div_ne_zero hnum hden

/-- At every radius, the two normalized endpoint sums are related by the
exact central core. -/
theorem normalizedEndpointFourSum342_eq_core_mul_eight_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    normalizedEndpointFourSum342 a q N =
      exactCentralCore342 a q N * normalizedEndpointEightSum342 a q N := by
  apply normalizedEndpointFourSum342_eq_exactCentralCore342_mul
    ha hq hqn hprod
  · rw [centeredHomogeneousEightPhiTerm_zero_eq_entryEndpoint
      a q N 0 ha hq]
    simpa using entryEndpointEightPhiTerm_central_ne_zero_of_products
      ha hq hqn hprod N
  · rw [centeredHomogeneousFourPhiTerm_zero_eq_entryEndpoint
      a q N 0 ha hq]
    simpa using entryEndpointFourPhiTerm_central_ne_zero_of_products
      ha hq hqn hprod N
  · exact centeredHomogeneousPrefactor_zero_ne_zero_of_products
      ha hq hqn hprod N

/-- Uniqueness of the two limits of the exact normalized Watson identity. -/
theorem normalizedEndpointFourLimit_eq_core_mul_centeredTheta
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hsource : sourceDomain a q) (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    ((1 - a * q) / (a * q)) *
        (firstSeries a q - secondSeries a q) =
      centralCoreLimit342 a q * centeredBaileyThetaSeries342 a q := by
  have hleft := tendsto_normalizedEndpointFourSum342
    ha hq hsource hden hprod haq
  have hright := (tendsto_exactCentralCore342 ha hq hsource.1 hprod).mul
    (tendsto_normalizedEndpointEightSum342 hq hsource hprod)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall fun N =>
    (normalizedEndpointFourSum342_eq_core_mul_eight_of_products
      ha hq hsource.1 hprod N).symm

/-- The source bilateral difference is the central-core limit times the
centered theta limit, with the scalar dictated by the literal `4phi3`
normalization. -/
theorem sourceSeriesDifference_eq_centralCore_mul_centeredTheta
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hsource : sourceDomain a q) (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    firstSeries a q - secondSeries a q =
      (a * q / (1 - a * q)) *
        (centralCoreLimit342 a q * centeredBaileyThetaSeries342 a q) := by
  rw [← normalizedEndpointFourLimit_eq_core_mul_centeredTheta
    ha hq hsource hden hprod haq]
  field_simp [ha, hq, haq]

/-! ## Jacobi product transport -/

/-- Shifting the two reciprocal theta parameters once transports the
centered orientation to the orientation printed in the source. -/
theorem centeredBaileyThetaSeries342_transport
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1) :
    a ^ 3 * centeredBaileyThetaSeries342 a q =
      baileyThetaSeries342 a q := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hcbase : (a ^ 3 * q ^ 6) * a⁻¹ ^ 3 = q ^ 6 := by
    field_simp [ha]
  have hpbase : (q ^ 6 / a ^ 3) * a ^ 3 = q ^ 6 := by
    field_simp [ha]
  have hc := ramanujanTheta_eq_thetaProduct
    (a ^ 3 * q ^ 6) (a⁻¹ ^ 3)
    (mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 6 hq))
    (pow_ne_zero 3 (inv_ne_zero ha)) (by rwa [hcbase])
  have hp := ramanujanTheta_eq_thetaProduct
    (q ^ 6 / a ^ 3) (a ^ 3)
    (div_ne_zero (pow_ne_zero 6 hq) (pow_ne_zero 3 ha))
    (pow_ne_zero 3 ha) (by rwa [hpbase])
  rw [centeredBaileyThetaSeries342_eq_theta,
    baileyThetaSeries342_eq_theta, hc, hp]
  unfold ramanujanThetaProduct
  rw [hcbase, hpbase]
  have hinv := qPochhammerInfinity_eq_finite_mul_shift
    (-a⁻¹ ^ 3) (q ^ 6) hq6 1
  have ha3 := qPochhammerInfinity_eq_finite_mul_shift
    (-a ^ 3) (q ^ 6) hq6 1
  simp [Upstream.finiteQPoch] at hinv ha3
  have hinv' :
      qPochhammerInfinity (-a⁻¹ ^ 3) (q ^ 6) =
        (1 + a⁻¹ ^ 3) *
          qPochhammerInfinity (-(q ^ 6 / a ^ 3)) (q ^ 6) := by
    convert hinv using 1 <;> (try rfl) <;> field_simp [ha]
  rw [hinv', ha3]
  field_simp [ha]
  ring

/-- The Euler and signed Euler products cancel the residual base-`q`
factor created by the source's `psi`. -/
theorem qPochhammerInfinity_q_mul_neg_q342
    {q : ℂ} (hqn : ‖q‖ < 1) :
    qPochhammerInfinity q (q ^ 2) *
        qPochhammerInfinity (-q) q = 1 := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hEuler := eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  have heven := qPochhammerInfinity_even_odd q q hqn
  have hmul := qPochhammerInfinity_mul_neg q q hqn
  have hmul' := hmul
  rw [heven] at hmul'
  have hcancel :
      qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) q =
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    convert hmul' using 1 <;> (try rfl) <;> ring
  apply mul_right_cancel₀ hEuler
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcancel

/-- The three nonzero factors in the source denominator theta product. -/
theorem sourceDenominatorThetaProduct_factors_ne_zero342
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-(q ^ 2 / a)) (q ^ 2) ≠ 0 ∧
      qPochhammerInfinity (-a) (q ^ 2) ≠ 0 ∧
        qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 := by
  have ha := hsource.2
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  have hab : q ^ 2 / a ≠ 0 := div_ne_zero (pow_ne_zero 2 hq) ha
  have hbase : q ^ 2 / a * a = q ^ 2 := by
    field_simp [ha]
  have hnorm : ‖q ^ 2 / a * a‖ < 1 := by rwa [hbase]
  have htheta := hden.2.2.2.2.2
  rw [ramanujanTheta_eq_thetaProduct
    (q ^ 2 / a) a hab ha hnorm] at htheta
  unfold ramanujanThetaProduct at htheta
  rw [hbase] at htheta
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htheta).1).1,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htheta).1).2,
    (mul_ne_zero_iff.mp htheta).2⟩

/-- After elementary even/odd, signed-pair, and one-step product
factorizations, the exact central core has the source denominator factors. -/
theorem centralCoreLimit342_mul_sourceScalar_eq_product
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hsource : sourceDomain a q) (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    (a * q / (1 - a * q)) * centralCoreLimit342 a q =
      a ^ 2 * q /
        (qPochhammerInfinity (a * q) q *
          qPochhammerInfinity (-a) (q ^ 2) *
          qPochhammerInfinity (-q / a) q *
          qPochhammerInfinity q (q ^ 2)) := by
  have hqn := hsource.1
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have htheta := sourceDenominatorThetaProduct_factors_ne_zero342
    hsource hq hden
  have hnegqaq : qPochhammerInfinity (-q / a) q ≠ 0 := by
    have hsplit := qPochhammerInfinity_even_odd (-q / a) q hqn
    have hsplit' : qPochhammerInfinity (-q / a) q =
        qPochhammerInfinity (-q / a) (q ^ 2) *
          qPochhammerInfinity (-(q ^ 2 / a)) (q ^ 2) := by
      convert hsplit using 1 <;> (try rfl) <;> field_simp [ha] <;> ring
    rw [hsplit']
    exact mul_ne_zero hprod.negAq_backward htheta.1
  have hrecip :
      qPochhammerInfinity (1 / a) (q ^ 2) *
          qPochhammerInfinity (q / a) (q ^ 2) =
        qPochhammerInfinity (1 / a) q := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (qPochhammerInfinity_even_odd (1 / a) q hqn).symm
  have hrecipDen :
      qPochhammerInfinity (1 / (a ^ 2 * q ^ 2)) (q ^ 2) =
        (1 - 1 / (a ^ 2 * q ^ 2)) *
          (qPochhammerInfinity (1 / a) q *
            qPochhammerInfinity (-1 / a) q) := by
    have hshift := qPochhammerInfinity_eq_finite_mul_shift
      (1 / (a ^ 2 * q ^ 2)) (q ^ 2) hQ 1
    simp [Upstream.finiteQPoch] at hshift
    have hshift' :
        qPochhammerInfinity (1 / (a ^ 2 * q ^ 2)) (q ^ 2) =
          (1 - 1 / (a ^ 2 * q ^ 2)) *
            qPochhammerInfinity (1 / a ^ 2) (q ^ 2) := by
      convert hshift using 1 <;> (try rfl) <;> field_simp [ha, hq] <;> ring
    rw [hshift']
    congr 1
    convert (qPochhammerInfinity_mul_neg (1 / a) q hqn).symm using 1 <;> (try rfl) <;>
      field_simp [ha] <;> ring
  have hsqSplit :
      qPochhammerInfinity (a ^ 2 * (q ^ 2) ^ 2) (q ^ 2) =
        qPochhammerInfinity (a * q ^ 2) q *
          qPochhammerInfinity (-a * q ^ 2) q := by
    convert (qPochhammerInfinity_mul_neg
      (a * q ^ 2) q hqn).symm using 1 <;> (try rfl) <;> ring
  have hnegSplit :
      qPochhammerInfinity (-a * q ^ 2) q =
        qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-a * q ^ 3) (q ^ 2) := by
    convert qPochhammerInfinity_even_odd
      (-a * q ^ 2) q hqn using 1 <;> (try rfl) <;> ring
  have hposShift :
      qPochhammerInfinity (a * q) q =
        (1 - a * q) * qPochhammerInfinity (a * q ^ 2) q := by
    have h := qPochhammerInfinity_eq_finite_mul_shift
      (a * q) q hqn 1
    rw [show a * q * q ^ 1 = a * q ^ 2 by ring] at h
    simpa [Upstream.finiteQPoch] using h
  have hnegAShift :
      qPochhammerInfinity (-a) (q ^ 2) =
        (1 + a) * qPochhammerInfinity (-a * q ^ 2) (q ^ 2) := by
    have h := qPochhammerInfinity_eq_finite_mul_shift
      (-a) (q ^ 2) hQ 1
    simpa [Upstream.finiteQPoch] using h
  have hnegInvShift :
      qPochhammerInfinity (-1 / a) q =
        (1 + 1 / a) * qPochhammerInfinity (-q / a) q := by
    have h := qPochhammerInfinity_eq_finite_mul_shift
      (-1 / a) q hqn 1
    convert h using 1 <;> (try rfl) <;> simp [Upstream.finiteQPoch] <;>
      field_simp [ha] <;> ring
  have hSQ' :
      qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) ≠ 0 := by
    convert hprod.SQ_forward using 1 <;> (try rfl) <;> ring
  have hrecipQ :
      qPochhammerInfinity (1 / (a ^ 2 * q ^ 2)) (q ^ 2) ≠ 0 := by
    simpa only using hprod.SQ_backward
  have haqq : qPochhammerInfinity (a * q) q ≠ 0 :=
    hden.2.2.2.1
  have hnegAQ : qPochhammerInfinity (-a) (q ^ 2) ≠ 0 :=
    htheta.2.1
  have hnegqaq' : qPochhammerInfinity (-(q / a)) q ≠ 0 := by
    simpa only [neg_div] using hnegqaq
  unfold centralCoreLimit342
  dsimp only
  field_simp [ha, hq, haq, hSQ', hprod.q_forward,
    hrecipQ, haqq, hnegAQ, hnegqaq']
  rw [show (1 - a ^ 2 * q ^ 2) *
      qPochhammerInfinity (1 / a) (q ^ 2) *
        qPochhammerInfinity (q / a) (q ^ 2) =
      (1 - a ^ 2 * q ^ 2) *
        (qPochhammerInfinity (1 / a) (q ^ 2) *
          qPochhammerInfinity (q / a) (q ^ 2)) by ring,
    hrecip, hrecipDen]
  rw [show qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) =
      qPochhammerInfinity (a ^ 2 * (q ^ 2) ^ 2) (q ^ 2) by ring,
    hsqSplit, hnegSplit, hposShift, hnegAShift, hnegInvShift]
  field_simp [ha, hq]
  ring

/-- The source denominator already excludes the scalar pole `a*q = 1`. -/
theorem one_sub_aq_ne_zero_of_denominatorAdmissible
    {a q : ℂ} (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q) :
    1 - a * q ≠ 0 := by
  have hpoch : qPochhammerInfinity (a * q) q ≠ 0 :=
    hden.2.2.2.1
  rw [qPochhammerInfinity_eq_finite_mul_shift
    (a * q) q hsource.1 1] at hpoch
  have hfirst : Upstream.finiteQPoch (a * q) q 1 ≠ 0 :=
    (mul_ne_zero_iff.mp hpoch).1
  simpa [Upstream.finiteQPoch] using hfirst

/-- The limiting central core and centered theta are exactly the product
quotient printed on the right of Entry 3.4.2. -/
theorem centralCore_mul_centeredTheta_eq_sourceProduct
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hsource : sourceDomain a q) (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    (a * q / (1 - a * q)) *
        (centralCoreLimit342 a q * centeredBaileyThetaSeries342 a q) =
      sourceNumerator a q / sourceProductDenominator a q := by
  have htheta := centeredBaileyThetaSeries342_transport
    ha hq hsource.1
  have hcore := centralCoreLimit342_mul_sourceScalar_eq_product
    ha hq hsource hden hprod haq
  have hdenFactors := sourceDenominatorThetaProduct_factors_ne_zero342
    hsource hq hden
  have hbase : q ^ 2 / a * a = q ^ 2 := by
    field_simp [ha]
  have hnorm : ‖q ^ 2 / a * a‖ < 1 := by
    rw [hbase, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  have hdenTheta := ramanujanTheta_eq_thetaProduct
    (q ^ 2 / a) a (div_ne_zero (pow_ne_zero 2 hq) ha) ha hnorm
  have hnegSplit : qPochhammerInfinity (-q / a) q =
      qPochhammerInfinity (-q / a) (q ^ 2) *
        qPochhammerInfinity (-(q ^ 2 / a)) (q ^ 2) := by
    convert qPochhammerInfinity_even_odd
      (-q / a) q hsource.1 using 1 <;> (try rfl) <;> field_simp [ha] <;> ring
  have hnegSplit' : qPochhammerInfinity (-(q / a)) q =
      qPochhammerInfinity (-(q / a)) (q ^ 2) *
        qPochhammerInfinity (-(q ^ 2 / a)) (q ^ 2) := by
    simpa only [neg_div] using hnegSplit
  have hnegqaq : qPochhammerInfinity (-q / a) q ≠ 0 := by
    rw [hnegSplit]
    exact mul_ne_zero hprod.negAq_backward hdenFactors.1
  have hqcancel := qPochhammerInfinity_q_mul_neg_q342 hsource.1
  rw [← mul_assoc, hcore]
  unfold sourceNumerator sourceProductDenominator
  rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hsource.1,
    ← baileyThetaSeries342_eq_theta, hdenTheta]
  unfold ramanujanThetaProduct
  rw [hbase]
  field_simp [ha, hden.2.2.2.1, hden.2.2.2.2.1,
    hdenFactors.1, hdenFactors.2.1, hdenFactors.2.2,
    hnegqaq, hprod.q_forward]
  rw [← htheta, hnegSplit']
  have hnegBack' : qPochhammerInfinity (-(q / a)) (q ^ 2) ≠ 0 := by
    simpa only [neg_div] using hprod.negAq_backward
  field_simp [hnegBack', hdenFactors.1]
  rw [show centeredBaileyThetaSeries342 a q *
        qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (-q) q =
      centeredBaileyThetaSeries342 a q *
        (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) q) by ring,
    hqcancel]
  ring

/-- Entry 3.4.2 on the nonzero-base Watson product locus. -/
theorem statement_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hsource : sourceDomain a q) (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q) :
    statement a q := by
  have haq := one_sub_aq_ne_zero_of_denominatorAdmissible hsource hden
  unfold statement
  calc
    firstSeries a q - secondSeries a q =
        (a * q / (1 - a * q)) *
          (centralCoreLimit342 a q *
            centeredBaileyThetaSeries342 a q) :=
      sourceSeriesDifference_eq_centralCore_mul_centeredTheta
        ha hq hsource hden hprod haq
    _ = sourceNumerator a q / sourceProductDenominator a q :=
      centralCore_mul_centeredTheta_eq_sourceProduct
        ha hq hsource hden hprod haq

/-! ## The degenerate base -/

/-- At `q=0`, both unilateral series and the printed numerator vanish. -/
@[simp] theorem statement_zero342 (a : ℂ) : statement a 0 := by
  simp [statement, firstSeries, firstTerm, secondSeries, secondTerm,
    sourceNumerator]

/-- Entry 3.4.2 on its entire corrected Watson product locus.  The proof
separates the degenerate base from the reciprocal-coordinate argument, so
the public theorem has no route-specific `q ≠ 0` premise. -/
theorem statement_of_products_all
    {a q : ℂ} (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q) :
    statement a q := by
  by_cases hq : q = 0
  · subst q
    exact statement_zero342 a
  · exact statement_of_products hsource.2 hq hsource hden hprod

/-! ## Superseded normalization candidate

The normalized Watson identity for Entry 3.4.2:
```text
centeredHomogeneousPrefactor(0, N) × finiteHomogeneousFourPhiSum(0, N) =
  finiteHomogeneousEightPhiSum(0, N)
```

was previously conjectured to decompose into:
```text
finiteBaileyPrefactorCore342(0, N) × finiteRightDeformationSum342(N) =
  finiteLeftDeformationSum342(N)
```

An exact coefficient and numerical audit disproved this factorization for the
current definitions.  The declarations are retained as compiled exploratory
infrastructure; the exact central-quotient normalization above replaces it.
-/

end RNotes.PartII.Chapter03.Entry_3_4_2


