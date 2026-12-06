-- Prove2me | Definitions.hex_c8.hex_af.Def_RNotes_PartII_Chapter03_Entry_3_4_2_NormalizedFour
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_NormalizedFour
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:37:23.770189+00:00
-- url     : https://prove2.me/theorems/c8af0ee4-03e2-5b66-8d69-d5bf03db939b
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_NormalizedFour
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_NormalizedFour` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_NormalizedFour of the rnote repository at 10f18208.

import Definitions.hex_c4.hex_46.Def_RNotes_PartII_Chapter03_Entry_3_4_2_ExactCentralCore
import Definitions.hex_c8.hex_96.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointFourNegativeLimit

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: exact normalization of the endpoint `4phi3` sum

This file identifies the literal central normalization of the finite
endpoint `4phi3` sum with its positive and strict-negative Cauchy
corrections.  The negative split requires the removed numerator and
denominator tails to be nonzero.  We derive that finite regularity directly
from the two-sided Watson product package.

The resulting finite identity uses one common radius in every correction.
This distinction matters analytically: the earlier theorem
`tendsto_endpointCauchySum` uses radius `N + (m + 1)` in its `m`-th negative
summand, so it is not itself the limit theorem for the finite normalized
sum proved here.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open RNotes.PartII.Chapter03.Entry_3_4_1
open Chapter02.LimitingSearsThomae
open Filter Topology

/-! ## Finite regularity of the backward tails -/

/-- The global two-sided product package makes every removed backward tail
in the endpoint `4phi3` split nonzero. -/
theorem entryEndpointFourNegativeTailRegular_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q)
    (N d : ℕ) :
    EntryEndpointFourNegativeTailRegular a q N d := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hAQback : qPochhammerInfinity (Q / (a * Q)) Q ≠ 0 := by
    convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp only [Q]
    field_simp [ha, hq]
  have haqQback : qPochhammerInfinity (Q / (a * q * Q)) Q ≠ 0 := by
    convert hprod.aqQ_backward using 1 <;> (try rfl) <;> dsimp only [Q]
    field_simp [ha, hq]
  have hnegAqback : qPochhammerInfinity (Q / (-a * q)) Q ≠ 0 := by
    convert hprod.negAq_backward using 1 <;> (try rfl) <;> dsimp only [Q]
    field_simp [ha, hq]
  have hreciprocal :
      Upstream.finiteQPoch (Q⁻¹ ^ (N + d)) Q d ≠ 0 := by
    have hreflect := finiteQPoch_reverse (Q⁻¹ ^ N) Q
      (pow_ne_zero N (inv_ne_zero hQ0)) hQ0 d
    have hparameter : Q / Q⁻¹ ^ N = Q ^ (N + 1) := by
      rw [div_eq_mul_inv, ← inv_pow, inv_inv, pow_succ']
    have htail : Upstream.finiteQPoch (Q ^ (N + 1)) Q d ≠ 0 := by
      apply finiteQPoch_ne_zero_of_norm_lt_one _ _ _ hQ
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
    rw [← pow_add] at hreflect
    rw [hreflect, hparameter]
    exact mul_ne_zero
      (mul_ne_zero
        (pow_ne_zero d (neg_ne_zero.mpr
          (pow_ne_zero N (inv_ne_zero hQ0))))
        (pow_ne_zero _ (inv_ne_zero hQ0)))
      htail
  have hnegAq :
      Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d ≠ 0 :=
    finiteQPoch_centered_ne_zero (-a * q) Q hQ0 hQ
      hprod.negAq_forward hnegAqback d d
  have hqtail :
      Upstream.finiteQPoch (q * Q ^ (N - d)) Q d ≠ 0 := by
    apply finiteQPoch_ne_zero_of_norm_lt_one _ _ _ hQ
    rw [norm_mul, norm_pow]
    have hpow : ‖Q‖ ^ (N - d) ≤ 1 :=
      pow_le_one₀ (norm_nonneg Q) hQ.le
    calc
      ‖q‖ * ‖Q‖ ^ (N - d) ≤ ‖q‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg q)
      _ = ‖q‖ := mul_one _
      _ < 1 := hqn
  have hscalar : (-a / q * Q ^ (N + 2)) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr ha) hq)
      (pow_ne_zero _ hQ0))
  have hQtail :
      Upstream.finiteQPoch (Q ^ (N - d + 1)) Q d ≠ 0 := by
    apply finiteQPoch_ne_zero_of_norm_lt_one _ _ _ hQ
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have haQ :
      Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ d) Q d ≠ 0 :=
    finiteQPoch_centered_ne_zero (a * Q) Q hQ0 hQ
      hprod.aQ_forward hAQback d d
  have haqQ :
      Upstream.finiteQPoch ((a * q * Q) * Q⁻¹ ^ d) Q d ≠ 0 :=
    finiteQPoch_centered_ne_zero (a * q * Q) Q hQ0 hQ
      hprod.aqQ_forward haqQback d d
  constructor
  · unfold entryEndpointFourNegativeTailNum
    dsimp only
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hreciprocal hnegAq) hqtail)
      hscalar
  · unfold entryEndpointFourNegativeTailDen
    dsimp only
    exact mul_ne_zero (mul_ne_zero hQtail haQ) haqQ

/-! ## The exact common-radius decomposition -/

/-- The central endpoint `4phi3` coefficient is nonzero on the global
Watson product locus. -/
theorem entryEndpointFourPhiTerm_central_ne_zero_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    entryEndpointFourPhiTerm a q N N ≠ 0 := by
  have htail := entryEndpointFourNegativeTailRegular_of_products
    ha hq hqn hprod N N
  rw [entryEndpointFourPhiTerm_eq_reduced a q N N ha hq,
    entryEndpointFourReducedTerm_eq_raw]
  apply div_ne_zero
  · have heq : entryEndpointFourRawNum a q N N =
        entryEndpointFourNegativeTailNum a q N N := by
      unfold entryEndpointFourRawNum entryEndpointFourNegativeTailNum
      dsimp only
      rw [show N + N = 2 * N by omega, Nat.sub_self, pow_zero, mul_one]
    rw [heq]
    exact htail.numerator_ne_zero
  · have heq : entryEndpointFourRawDen a q N N =
        entryEndpointFourNegativeTailDen a q N N := by
      unfold entryEndpointFourRawDen entryEndpointFourNegativeTailDen
      dsimp only
      have hsub : N - N = 0 := by omega
      rw [hsub]
      ring_nf
    rw [heq]
    exact htail.denominator_ne_zero

/-- Dividing the finite endpoint `4phi3` sum by its central coefficient
leaves exactly the positive and strict-negative corrections at one common
radius. -/
theorem normalizedEndpointFourSum342_eq_corrections
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hcentral : entryEndpointFourPhiTerm a q N N ≠ 0)
    (hneg : ∀ m < N,
      EntryEndpointFourNegativeTailRegular a q N (m + 1)) :
    normalizedEndpointFourSum342 a q N =
      (∑ n ∈ Finset.range (N + 1),
        entryEndpointFourPositiveCorrection a q N n) +
      ∑ m ∈ Finset.range N,
        entryEndpointFourNegativeCorrection a q N (m + 1) := by
  have hpos :
      (∑ n ∈ Finset.range (N + 1),
          centeredHomogeneousFourPhiTerm a q 0 N (n : ℤ)) =
        ∑ n ∈ Finset.range (N + 1),
          entryEndpointFourPhiTerm a q N N *
            entryEndpointFourPositiveCorrection a q N n := by
    apply Finset.sum_congr rfl
    intro n _hn
    exact centeredHomogeneousFourPhiTerm_zero_natCast_split
      a q N n ha hq
  have hnegative :
      (∑ m ∈ Finset.range N,
          centeredHomogeneousFourPhiTerm a q 0 N (Int.negSucc m)) =
        ∑ m ∈ Finset.range N,
          entryEndpointFourPhiTerm a q N N *
            entryEndpointFourNegativeCorrection a q N (m + 1) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmN := Finset.mem_range.mp hm
    exact centeredHomogeneousFourPhiTerm_zero_negSucc_split
      a q N m hmN ha hq (hneg m hmN)
  unfold normalizedEndpointFourSum342 finiteHomogeneousFourPhiSum
  rw [centeredHomogeneousFourPhiTerm_zero_eq_entryEndpoint
      a q N 0 ha hq,
    hpos, hnegative]
  have hfactor :
      (∑ n ∈ Finset.range (N + 1),
          entryEndpointFourPhiTerm a q N N *
            entryEndpointFourPositiveCorrection a q N n) +
        (∑ m ∈ Finset.range N,
          entryEndpointFourPhiTerm a q N N *
            entryEndpointFourNegativeCorrection a q N (m + 1)) =
        entryEndpointFourPhiTerm a q N N *
          ((∑ n ∈ Finset.range (N + 1),
              entryEndpointFourPositiveCorrection a q N n) +
            ∑ m ∈ Finset.range N,
              entryEndpointFourNegativeCorrection a q N (m + 1)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [hfactor]
  exact mul_div_cancel_left₀ _ hcentral

/-- Product admissibility discharges both the central coefficient and every
negative-tail hypothesis in the exact finite decomposition. -/
theorem normalizedEndpointFourSum342_eq_corrections_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    normalizedEndpointFourSum342 a q N =
      (∑ n ∈ Finset.range (N + 1),
        entryEndpointFourPositiveCorrection a q N n) +
      ∑ m ∈ Finset.range N,
        entryEndpointFourNegativeCorrection a q N (m + 1) := by
  exact normalizedEndpointFourSum342_eq_corrections a q N ha hq
    (entryEndpointFourPhiTerm_central_ne_zero_of_products
      ha hq hqn hprod N)
    (fun m _hm => entryEndpointFourNegativeTailRegular_of_products
      ha hq hqn hprod N (m + 1))

/-- The common-radius Cauchy sum corresponding literally to the normalized
finite endpoint `4phi3` sum. -/
noncomputable def endpointFourCommonRadiusCauchySum
    (a q : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1),
      (a * q / (1 - a * q)) *
        entryEndpointFourPositiveCorrection a q N n) +
    ∑ m ∈ Finset.range N,
      (a * q / (1 - a * q)) *
        entryEndpointFourNegativeCorrection a q N (m + 1)

/-- Restoring the source scalar turns the normalized finite endpoint sum
into the literal common-radius Cauchy sum. -/
theorem normalizedEndpointFourSum342_mul_scalar_eq_commonRadius
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    (a * q / (1 - a * q)) * normalizedEndpointFourSum342 a q N =
      endpointFourCommonRadiusCauchySum a q N := by
  rw [normalizedEndpointFourSum342_eq_corrections_of_products
    ha hq hqn hprod N]
  unfold endpointFourCommonRadiusCauchySum
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]

/-! ## Uniform control at one common radius -/

/-- The extra `Q^(2d)` in the negative deformation absorbs the entire
backward distance.  Reindexing the existing triangular reversal at radius
`N+2d` removes the artificial restriction `d ≤ N`. -/
theorem inverseParameterDeformation_two_mul_shift
    (Q : ℂ) (N d : ℕ) :
    inverseParameterDeformation Q (Q ^ (2 * d) * Q ^ N) d =
      (-1 : ℂ) ^ d * Q ^ Nat.choose d 2 *
        Upstream.finiteQPoch (Q ^ (N + d + 1)) Q d := by
  have h := inverseParameterDeformation_const_mul_qpow
    Q 1 (N + 2 * d) d (by omega)
  rw [show Q ^ (2 * d) * Q ^ N = Q ^ (N + 2 * d) by
    rw [← pow_add]
    congr 1
    omega]
  have hexponent : N + 2 * d + 1 - d = N + d + 1 := by omega
  simpa only [one_mul, hexponent] using h

/-- The negative correction factorization is valid for every base radius;
the previous `d ≤ N` assumption was only an artifact of applying the
generic deformation reversal before absorbing its `Q^(2d)` scale. -/
theorem entryEndpointFourNegativeCorrection_eq_mul_correction_all
    (a q : ℂ) (N d : ℕ) (hq : q ≠ 0) :
    entryEndpointFourNegativeCorrection a q (N + d) d =
      entryEndpointFourNegativeLimitTerm a q d *
        (Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) d *
          inverseParameterDeformation (q ^ 2) 0 d /
          (Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d *
            inverseParameterDeformation
              (q ^ 2) ((q ^ 2) ^ (2 * d) * (q ^ 2) ^ N) d)) := by
  have hQ : (q ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 hq
  unfold entryEndpointFourNegativeCorrection
  rw [entryEndpointFourNegativeTailNum_add_eq_deformed a q N d hq]
  unfold entryEndpointFourNegativeDeformedTailNum
    entryEndpointFourNegativeTailDen
    entryEndpointFourNegativeLimitTerm
  dsimp only
  rw [show (N + d) - d + 1 = N + 1 from by omega]
  have hsign : ((-1 : ℂ) ^ d * (q ^ 2) ^ Nat.choose d 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero d (by norm_num)) (pow_ne_zero _ hQ)
  simp only [inverseParameterDeformation_at_zero]
  field_simp [hsign]

/-- The correction ratio is uniformly bounded for all pairs `(N,d)`, not
only on the smaller triangle `d ≤ N`. -/
theorem exists_negativeCorrection_ratio_norm_bound_all
    (q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N d : ℕ,
      ‖Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) d *
          inverseParameterDeformation (q ^ 2) 0 d /
        (Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d *
          inverseParameterDeformation
            (q ^ 2) ((q ^ 2) ^ (2 * d) * (q ^ 2) ^ N) d)‖ ≤ C := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    Chapter02.LimitingSearsThomae.exists_shiftedFinitePoch_norm_bound Q Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound
      q Q hQ (qPochhammerInfinity_ne_zero_of_norm_lt_one q Q hqn hQ)
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound
      Q Q hQ (eulerPochhammerInfinity_ne_zero Q hQ)
  refine ⟨C₁ * C₂ * C₃,
    mul_nonneg (mul_nonneg hC₁0 hC₂0) hC₃0, ?_⟩
  intro N d
  have hsign : (-1 : ℂ) ^ d * Q ^ Nat.choose d 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero d (by norm_num)) (pow_ne_zero _ hQ0)
  rw [inverseParameterDeformation_at_zero,
    inverseParameterDeformation_two_mul_shift]
  rw [pow_succ' Q N, show Q ^ (N + d + 1) = Q * Q ^ (N + d) by
    rw [pow_succ']]
  dsimp only [Q]
  rw [show Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) d *
      ((-1 : ℂ) ^ d * (q ^ 2) ^ Nat.choose d 2) /
    (Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d *
      ((-1 : ℂ) ^ d * (q ^ 2) ^ Nat.choose d 2 *
        Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N + d))
          (q ^ 2) d)) =
    Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) d /
      Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d *
    (1 / Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ (N + d))
      (q ^ 2) d) from by field_simp [hsign]]
  rw [norm_mul, norm_div, one_div, norm_inv]
  calc
    ‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) d‖ /
          ‖Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d‖ *
        ‖Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ (N + d)) (q ^ 2) d‖⁻¹ =
      ‖Upstream.finiteQPoch ((q ^ 2) * (q ^ 2) ^ N) (q ^ 2) d‖ *
        ‖(Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) d)⁻¹‖ *
        ‖(Upstream.finiteQPoch
          ((q ^ 2) * (q ^ 2) ^ (N + d)) (q ^ 2) d)⁻¹‖ := by
      rw [norm_inv, norm_inv]
      ring
    _ ≤ C₁ * C₂ * C₃ :=
      mul_le_mul
        (mul_le_mul (hC₁ N d) (hC₂ N d) (norm_nonneg _) hC₁0)
        (hC₃ (N + d) d) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0)

/-- The strict-negative term at the literal common finite radius, extended
by zero outside its Cauchy triangle. -/
noncomputable def negativeCommonRadiusTerm
    (a q : ℂ) (N m : ℕ) : ℂ :=
  if m + 1 ≤ N then
    (a * q / (1 - a * q)) *
      entryEndpointFourNegativeCorrection a q N (m + 1)
  else 0

/-- For each fixed negative index, the common-radius term has the same
source limit as the earlier cofinal shifted-radius term. -/
theorem tendsto_negativeCommonRadiusTerm
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) (m : ℕ) :
    Tendsto (fun N : ℕ => negativeCommonRadiusTerm a q N m)
      atTop (nhds (-secondTerm a q m)) := by
  have ht := (tendsto_entryEndpointFourNegativeCorrection_central
    a q ha hq hqn hprod haq m).comp (tendsto_sub_atTop_nat (m + 1))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (m + 1)] with N hN
  simp only [Function.comp_apply, negativeCommonRadiusTerm, if_pos hN]
  rw [Nat.sub_add_cancel hN]

/-- Dominated convergence for the strict-negative half at one literal
common radius. -/
theorem tendsto_negativeCommonRadiusSum
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.range N,
        (a * q / (1 - a * q)) *
          entryEndpointFourNegativeCorrection a q N (m + 1))
      atTop (nhds (-secondSeries a q)) := by
  have hqn := hsource.1
  obtain ⟨C, hC0, hC⟩ :=
    exists_negativeCorrection_ratio_norm_bound_all q hq hqn
  have hsecond := secondTerm_summable hsource hden
  have hbound : Summable (fun m : ℕ => C * ‖secondTerm a q m‖) :=
    hsecond.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      ‖negativeCommonRadiusTerm a q N m‖ ≤
        C * ‖secondTerm a q m‖ :=
    Eventually.of_forall fun N m => by
      by_cases hm : m + 1 ≤ N
      · let K := N - (m + 1)
        have hNK : K + (m + 1) = N := Nat.sub_add_cancel hm
        rw [negativeCommonRadiusTerm, if_pos hm, ← hNK,
          entryEndpointFourNegativeCorrection_eq_mul_correction_all
            a q K (m + 1) hq]
        rw [show (a * q / (1 - a * q)) *
            (entryEndpointFourNegativeLimitTerm a q (m + 1) *
              (Upstream.finiteQPoch ((q ^ 2) ^ (K + 1)) (q ^ 2) (m + 1) *
                inverseParameterDeformation (q ^ 2) 0 (m + 1) /
                (Upstream.finiteQPoch (q * (q ^ 2) ^ K) (q ^ 2) (m + 1) *
                  inverseParameterDeformation (q ^ 2)
                    ((q ^ 2) ^ (2 * (m + 1)) * (q ^ 2) ^ K) (m + 1)))) =
            -secondTerm a q m *
              (Upstream.finiteQPoch ((q ^ 2) ^ (K + 1)) (q ^ 2) (m + 1) *
                inverseParameterDeformation (q ^ 2) 0 (m + 1) /
                (Upstream.finiteQPoch (q * (q ^ 2) ^ K) (q ^ 2) (m + 1) *
                  inverseParameterDeformation (q ^ 2)
                    ((q ^ 2) ^ (2 * (m + 1)) * (q ^ 2) ^ K) (m + 1))) from by
              rw [← entryEndpointFourNegativeLimitTerm_central_eq_neg_secondTerm
                a q m ha hq haq]
              ring,
          norm_mul, norm_neg]
        calc
          ‖secondTerm a q m‖ *
              ‖Upstream.finiteQPoch ((q ^ 2) ^ (K + 1)) (q ^ 2) (m + 1) *
                inverseParameterDeformation (q ^ 2) 0 (m + 1) /
                (Upstream.finiteQPoch (q * (q ^ 2) ^ K) (q ^ 2) (m + 1) *
                  inverseParameterDeformation (q ^ 2)
                    ((q ^ 2) ^ (2 * (m + 1)) * (q ^ 2) ^ K) (m + 1))‖ ≤
              ‖secondTerm a q m‖ * C :=
            mul_le_mul_of_nonneg_left (hC K (m + 1))
              (norm_nonneg (secondTerm a q m))
          _ = C * ‖secondTerm a q m‖ := mul_comm _ _
      · rw [negativeCommonRadiusTerm, if_neg hm, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_negativeCommonRadiusTerm a q ha hq hqn hprod haq)
    hdominated
  have hfinite (N : ℕ) :
      (∑' m : ℕ, negativeCommonRadiusTerm a q N m) =
        ∑ m ∈ Finset.range N,
          (a * q / (1 - a * q)) *
            entryEndpointFourNegativeCorrection a q N (m + 1) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [negativeCommonRadiusTerm, if_pos]
      exact Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hm)
    · intro m hm
      rw [negativeCommonRadiusTerm, if_neg]
      simpa [Finset.mem_range] using hm
  rw [show -secondSeries a q = ∑' m : ℕ, -secondTerm a q m from by
    rw [secondSeries, tsum_neg]]
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

/-- The literal common-radius Cauchy sum converges to the two source
unilateral series. -/
theorem tendsto_endpointFourCommonRadiusCauchySum
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    Tendsto (endpointFourCommonRadiusCauchySum a q) atTop
      (nhds (firstSeries a q - secondSeries a q)) := by
  unfold endpointFourCommonRadiusCauchySum
  rw [show firstSeries a q - secondSeries a q =
      firstSeries a q + (-secondSeries a q) from sub_eq_add_neg _ _]
  exact (tendsto_positiveRadiusSum hsource hq hden).add
    (tendsto_negativeCommonRadiusSum ha hq hsource hden hprod haq)

/-- The source-scaled central normalization of the endpoint `4phi3` sum
has the required bilateral limit. -/
theorem tendsto_normalizedEndpointFourSum342_mul_scalar
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    Tendsto
      (fun N : ℕ => (a * q / (1 - a * q)) *
        normalizedEndpointFourSum342 a q N)
      atTop (nhds (firstSeries a q - secondSeries a q)) := by
  apply (tendsto_endpointFourCommonRadiusCauchySum
    ha hq hsource hden hprod haq).congr'
  exact Eventually.of_forall fun N =>
    (normalizedEndpointFourSum342_mul_scalar_eq_commonRadius
      ha hq hsource.1 hprod N).symm

/-- Equivalently, the unscaled normalized endpoint `4phi3` sum has an
explicit source-series limit. -/
theorem tendsto_normalizedEndpointFourSum342
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible a q)
    (hprod : WatsonCauchyProductRegular a q)
    (haq : 1 - a * q ≠ 0) :
    Tendsto (normalizedEndpointFourSum342 a q) atTop
      (nhds (((1 - a * q) / (a * q)) *
        (firstSeries a q - secondSeries a q))) := by
  have hcancel :
      ((1 - a * q) / (a * q)) * (a * q / (1 - a * q)) = 1 := by
    field_simp [ha, hq, haq]
  have hconst : Tendsto
      (fun _ : ℕ => (1 - a * q) / (a * q)) atTop
      (nhds ((1 - a * q) / (a * q))) := tendsto_const_nhds
  have ht := hconst.mul
    (tendsto_normalizedEndpointFourSum342_mul_scalar
      ha hq hsource hden hprod haq)
  simpa only [← mul_assoc, hcancel, one_mul] using ht

end RNotes.PartII.Chapter03.Entry_3_4_2


