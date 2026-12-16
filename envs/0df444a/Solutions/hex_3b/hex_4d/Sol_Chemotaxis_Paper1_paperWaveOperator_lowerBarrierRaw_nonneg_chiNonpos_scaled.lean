-- Prove2me | solution 1 for Chemotaxis.Paper1.paperWaveOperator_lowerBarrierRaw_nonneg_chiNonpos_scaled
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:38:25.867523+00:00
-- url     : https://prove2.me/submissions/45786589-84af-41a7-b27b-1ffba263c827

import Definitions.hex_14.hex_a0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityScaledPlateauOperatorNatural
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem scaledUpperBarrier_le_M (κ M x : ℝ) :
    scaledUpperBarrier κ M x ≤ M :=
  min_le_left _ _
theorem scaledUpperBarrier_le_scaled_exp (κ M x : ℝ) :
    scaledUpperBarrier κ M x ≤ M * Real.exp (-κ * x) :=
  min_le_right _ _
theorem InTimeWaveTrapSet.slice_cunif
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsCUnifBdd (u t) :=
  (h t ht).1
theorem InTimeWaveTrapSet.nonneg
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    0 ≤ u t x :=
  ((h t ht).2 x).1
theorem InTimeWaveTrapSet.le_scaledUpperBarrier
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    u t x ≤ scaledUpperBarrier κ M x :=
  ((h t ht).2 x).2
theorem InTimeWaveTrapSet.le_M
    {κ M T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : InTimeWaveTrapSet κ M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : ℝ) :
    u t x ≤ M :=
  le_trans (h.le_scaledUpperBarrier ht x) (scaledUpperBarrier_le_M κ M x)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology Set MeasureTheory Real
noncomputable section
namespace Chemotaxis.Paper1
/-- A nonnegative profile bounded by both `M` and a scaled exponential becomes
a member of the normalized paper trap after division by the tail scale. -/
theorem inWaveTrapSet_div_of_uniform_and_scaled_exp_bounds
    {u : ℝ → ℝ} {kappa M Q : ℝ}
    (hQ : 0 < Q) (hu : IsCUnifBdd u)
    (hu0 : ∀ x, 0 ≤ u x)
    (huM : ∀ x, u x ≤ M)
    (huexp : ∀ x, u x ≤ Q * Real.exp (-kappa * x)) :
    InWaveTrapSet kappa (max 1 (M / Q)) (fun x => u x / Q) := by
  constructor
  · constructor
    · exact hu.1.div_const Q
    · rcases hu.2 with ⟨A, hA⟩
      refine ⟨A / |Q|, ?_⟩
      intro x
      rw [abs_div]
      exact div_le_div_of_nonneg_right (hA x) (abs_nonneg Q)
  · intro x
    constructor
    · exact div_nonneg (hu0 x) hQ.le
    · apply le_min
      · exact ((div_le_div_iff_of_pos_right hQ).2 (huM x)).trans
          (le_max_right _ _)
      · exact (div_le_iff₀ hQ).2 (by simpa [mul_comm] using huexp x)
/-- Exact homogeneity of the unit frozen elliptic resolver under a positive
amplitude normalization. -/
theorem frozenElliptic_eq_rpow_mul_div_profile
    (p : CMParams) {u : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 < Q) (hu : ∀ x, 0 ≤ u x) (x : ℝ) :
    frozenElliptic p u x = Q ^ p.γ *
      frozenElliptic p (fun y => u y / Q) x := by
  unfold frozenElliptic Psi
  have hQ0 : 0 ≤ Q := hQ.le
  have hQpow : 0 < Q ^ p.γ := Real.rpow_pos_of_pos hQ _
  have hsource : ∀ y,
      (u y / Q) ^ p.γ = (u y) ^ p.γ / Q ^ p.γ := by
    intro y
    exact Real.div_rpow (hu y) hQ0 p.γ
  simp_rw [hsource]
  have hkernel :
      (fun y : ℝ => Real.exp (-Real.sqrt 1 * |x - y|) *
        ((u y) ^ p.γ / Q ^ p.γ)) =
      fun y : ℝ =>
        (Real.exp (-Real.sqrt 1 * |x - y|) * (u y) ^ p.γ) /
          Q ^ p.γ := by
    funext y
    ring
  rw [hkernel, MeasureTheory.integral_div]
  field_simp [ne_of_gt hQpow]
/-- The frozen resolver derivative has the same exact amplitude scaling. -/
theorem frozenElliptic_deriv_eq_rpow_mul_div_profile
    (p : CMParams) {u : ℝ → ℝ} {Q : ℝ}
    (hQ : 0 < Q) (hu : ∀ x, 0 ≤ u x) (x : ℝ) :
    deriv (frozenElliptic p u) x = Q ^ p.γ *
      deriv (frozenElliptic p (fun y => u y / Q)) x := by
  have hfun : frozenElliptic p u = fun z => Q ^ p.γ *
      frozenElliptic p (fun y => u y / Q) z := by
    funext z
    exact frozenElliptic_eq_rpow_mul_div_profile p hQ hu z
  rw [hfun, deriv_const_mul_field]
/-- Every slice of the paper's scaled finite-time trap becomes a normalized
coefficient-one wave-trap profile after division by its common scale. -/
theorem InTimeWaveTrapSet.div_slice_inWaveTrapSet_one
    {kappa M T : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : 0 < M) (h : InTimeWaveTrapSet kappa M T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    InWaveTrapSet kappa 1 (fun x => u t x / M) := by
  have hraw := inWaveTrapSet_div_of_uniform_and_scaled_exp_bounds
    hM (h.slice_cunif ht) (fun x => h.nonneg ht x)
      (fun x => h.le_M ht x)
      (fun x => (h.le_scaledUpperBarrier ht x).trans
        (scaledUpperBarrier_le_scaled_exp kappa M x))
  simpa [div_self (ne_of_gt hM)] using hraw
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
theorem paperDMin_one_le_paperScaledDMin
    (p : CMParams) {Q c kappa kappaTilde : ℝ}
    (hcond : PaperLemma42ExactConditions p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q) :
    paperDMin p.χ 1 kappa kappaTilde p.m p.γ c ≤
      paperScaledDMin p Q kappa kappaTilde c := by
  have hQpow : 1 ≤ Q ^ p.γ :=
    Real.one_le_rpow hQ (by linarith [p.hγ])
  have hK0 :
      0 ≤ paperSubsolutionK 1 kappa kappaTilde p.m p.γ :=
    paperSubsolutionK_nonneg_of_conditions hcond
  have hnum :
      1 + |p.χ| * paperSubsolutionK 1 kappa kappaTilde p.m p.γ ≤
        1 + |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde := by
    dsimp [paperScaledSubsolutionK]
    nlinarith [abs_nonneg p.χ,
      mul_le_mul_of_nonneg_right hQpow hK0]
  exact (div_le_div_iff_of_pos_right hcond.den_pos).2 hnum
/-- On a scaled time-trap slice, the derivative chemotaxis loss and the
algebraic `m+gamma` loss are bounded by the genuinely scaled constant.

The proof normalizes the slice by `Q`, invokes the already proved three-case
coefficient-one estimate, restores the exact resolver scaling, and uses
`1 ≤ Q^gamma` to absorb the algebraic term as well. -/
theorem paperLemma42_KTerm_le_scaled_of_inTimeWaveTrapSet
    (p : CMParams) {Q T c kappa kappaTilde D t x : ℝ}
    (hcond : PaperLemma42ExactConditions p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    {q : ℝ → ℝ → ℝ} (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus kappa kappaTilde D)) :
    p.m * (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
          |deriv (frozenElliptic p (q t)) x| *
          |deriv (lowerBarrierRaw kappa kappaTilde D) x| +
        lowerBarrierRaw kappa kappaTilde D x *
          (lowerBarrierRaw kappa kappaTilde D x) ^
            (p.m + p.γ - 1) ≤
      paperScaledSubsolutionK p Q kappa kappaTilde *
        Real.exp (-kappaTilde * x) := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hDbase :
      paperDMin p.χ 1 kappa kappaTilde p.m p.γ c < D :=
    lt_of_le_of_lt (paperDMin_one_le_paperScaledDMin p hcond hQ) hD
  have hnorm : InWaveTrapSet kappa 1 (fun y => q t y / Q) :=
    htrap.div_slice_inWaveTrapSet_one hQpos ht
  have hbase :=
    (PaperLemma42KTermEstimate_of_conditions hcond hDbase hD1)
      (fun y => q t y / Q) hnorm x hx
  have hQpow : 1 ≤ Q ^ p.γ :=
    Real.one_le_rpow hQ (by linarith [p.hγ])
  have hQpow0 : 0 ≤ Q ^ p.γ := le_trans zero_le_one hQpow
  have hWnonneg : 0 ≤ lowerBarrierRaw kappa kappaTilde D x := by
    exact lowerBarrierRaw_nonneg_on_paper_region hcond hDbase hx
  have hA0 :
      0 ≤ p.m * (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
          |deriv (frozenElliptic p (fun y => q t y / Q)) x| *
          |deriv (lowerBarrierRaw kappa kappaTilde D) x| := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (le_trans zero_le_one p.hm)
          (Real.rpow_nonneg hWnonneg _))
        (abs_nonneg _))
      (abs_nonneg _)
  have hB0 :
      0 ≤ lowerBarrierRaw kappa kappaTilde D x *
          (lowerBarrierRaw kappa kappaTilde D x) ^
            (p.m + p.γ - 1) := by
    exact mul_nonneg hWnonneg (Real.rpow_nonneg hWnonneg _)
  rw [frozenElliptic_deriv_eq_rpow_mul_div_profile p hQpos
    (fun y => htrap.nonneg ht y) x, abs_mul,
    abs_of_nonneg hQpow0]
  dsimp [paperScaledSubsolutionK]
  calc
    p.m * (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
          (Q ^ p.γ *
            |deriv (frozenElliptic p (fun y => q t y / Q)) x|) *
          |deriv (lowerBarrierRaw kappa kappaTilde D) x| +
        lowerBarrierRaw kappa kappaTilde D x *
          (lowerBarrierRaw kappa kappaTilde D x) ^
            (p.m + p.γ - 1)
        ≤ Q ^ p.γ *
            (p.m * (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
                |deriv (frozenElliptic p (fun y => q t y / Q)) x| *
                |deriv (lowerBarrierRaw kappa kappaTilde D) x| +
              lowerBarrierRaw kappa kappaTilde D x *
                (lowerBarrierRaw kappa kappaTilde D x) ^
                  (p.m + p.γ - 1)) := by
          nlinarith [mul_le_mul_of_nonneg_right hQpow hB0]
    _ ≤ Q ^ p.γ *
          (paperSubsolutionK 1 kappa kappaTilde p.m p.γ *
            Real.exp (-kappaTilde * x)) :=
      mul_le_mul_of_nonneg_left hbase hQpow0
    _ = Q ^ p.γ * paperSubsolutionK 1 kappa kappaTilde p.m p.γ *
          Real.exp (-kappaTilde * x) := by ring
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    (p : CMParams) {Q T c kappa kappaTilde D t x : ℝ}
    (hcond : PaperLemma42ExactConditions p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    {q : ℝ → ℝ → ℝ} (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus kappa kappaTilde D)) :
    0 ≤ paperWaveOperator p c (q t)
      (lowerBarrierRaw kappa kappaTilde D) x := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hDbase :
      paperDMin p.χ 1 kappa kappaTilde p.m p.γ c < D :=
    lt_of_le_of_lt (paperDMin_one_le_paperScaledDMin p hcond hQ) hD
  have hnorm : InWaveTrapSet kappa 1 (fun y => q t y / Q) :=
    htrap.div_slice_inWaveTrapSet_one hQpos ht
  have hlog :=
    (PaperLemma42LogisticEstimate_of_conditions hcond hDbase hD1)
      (fun y => q t y / Q) hnorm x hx
  have hK := paperLemma42_KTerm_le_scaled_of_inTimeWaveTrapSet
    p hcond hQ hD hD1 htrap ht hx
  have hχK := mul_le_mul_of_nonneg_left hK (abs_nonneg p.χ)
  have hbad :
      paperLemma42BadTerm p (q t)
          (lowerBarrierRaw kappa kappaTilde D) x ≤
        (1 + |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde) *
          Real.exp (-kappaTilde * x) := by
    dsimp [paperLemma42BadTerm]
    calc
      lowerBarrierRaw kappa kappaTilde D x *
            (lowerBarrierRaw kappa kappaTilde D x) ^ p.α +
          |p.χ| *
            (p.m * (lowerBarrierRaw kappa kappaTilde D x) ^ (p.m - 1) *
                |deriv (frozenElliptic p (q t)) x| *
                |deriv (lowerBarrierRaw kappa kappaTilde D) x| +
              lowerBarrierRaw kappa kappaTilde D x *
                (lowerBarrierRaw kappa kappaTilde D x) ^
                  (p.m + p.γ - 1))
          ≤ Real.exp (-kappaTilde * x) +
              |p.χ| *
                (paperScaledSubsolutionK p Q kappa kappaTilde *
                  Real.exp (-kappaTilde * x)) :=
        add_le_add hlog hχK
      _ = (1 + |p.χ| *
              paperScaledSubsolutionK p Q kappa kappaTilde) *
            Real.exp (-kappaTilde * x) := by ring
  set W : ℝ → ℝ := lowerBarrierRaw kappa kappaTilde D with hWdef
  set V : ℝ → ℝ := frozenElliptic p (q t) with hVdef
  set lin : ℝ :=
    D * paperSpeedDenominator c kappaTilde * Real.exp (-kappaTilde * x)
  set chem : ℝ :=
    -p.χ * p.m * (W x) ^ (p.m - 1) * deriv V x * deriv W x
  set good : ℝ := W x * (-p.χ * (W x) ^ (p.m - 1) * V x)
  set logistic : ℝ := W x * (W x) ^ p.α
  set derivBad : ℝ :=
    |p.χ| * (p.m * (W x) ^ (p.m - 1) * |deriv V x| * |deriv W x|)
  set gammaBad : ℝ := |p.χ| * (W x * (W x) ^ (p.m + p.γ - 1))
  have hW_nonneg : 0 ≤ W x := by
    rw [hWdef]
    exact lowerBarrierRaw_nonneg_on_paper_region hcond hDbase hx
  have hWpow_nonneg : 0 ≤ (W x) ^ (p.m - 1) :=
    Real.rpow_nonneg hW_nonneg _
  have hV_nonneg : 0 ≤ V x := by
    rw [hVdef]
    exact frozenElliptic_nonneg p (fun y => htrap.nonneg ht y) x
  have hminus_chi : -p.χ = |p.χ| := by
    rw [abs_of_nonpos hcond.hχ]
  have hchi : p.χ = -|p.χ| := by linarith
  have hcoef_nonneg :
      0 ≤ |p.χ| * (p.m * (W x) ^ (p.m - 1)) := by
    exact mul_nonneg (abs_nonneg p.χ)
      (mul_nonneg (le_trans zero_le_one p.hm) hWpow_nonneg)
  have hprod_lower :
      -(|deriv V x| * |deriv W x|) ≤ deriv V x * deriv W x := by
    have h := neg_abs_le (deriv V x * deriv W x)
    rwa [abs_mul] at h
  have hchem_lower : -derivBad ≤ chem := by
    have hmul := mul_le_mul_of_nonneg_left hprod_lower hcoef_nonneg
    dsimp [derivBad, chem] at hmul ⊢
    rw [hminus_chi]
    linarith
  have hgood_nonneg : 0 ≤ good := by
    dsimp [good]
    exact mul_nonneg hW_nonneg
      (mul_nonneg (mul_nonneg (neg_nonneg.mpr hcond.hχ) hWpow_nonneg)
        hV_nonneg)
  have hop :
      paperWaveOperator p c (q t) W x =
        lin + chem + good - logistic - gammaBad := by
    rw [hWdef]
    rw [paperWaveOperator_lowerBarrierRaw_eq_of_kappa_speed p (q t) x
      (ne_of_gt hcond.hκ0) hcond.hc]
    dsimp [lin, chem, good, logistic, gammaBad]
    rw [hVdef, hWdef]
    rw [hminus_chi, hchi]
    simp [abs_of_nonneg (abs_nonneg p.χ)]
    ring_nf
  have hbad_eq :
      paperLemma42BadTerm p (q t) W x =
        logistic + derivBad + gammaBad := by
    dsimp [paperLemma42BadTerm, logistic, derivBad, gammaBad]
    rw [hVdef]
    ring
  have hop_lower :
      lin - paperLemma42BadTerm p (q t) W x ≤
        paperWaveOperator p c (q t) W x := by
    rw [hbad_eq, hop]
    nlinarith [hchem_lower, hgood_nonneg]
  have hmargin :
      0 < D * paperSpeedDenominator c kappaTilde - 1 -
        |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde := by
    dsimp [paperScaledDMin] at hD
    rw [div_lt_iff₀ hcond.den_pos] at hD
    linarith
  have hleft :
      (D * paperSpeedDenominator c kappaTilde - 1 -
          |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde) *
          Real.exp (-kappaTilde * x) =
        lin -
          (1 + |p.χ| *
            paperScaledSubsolutionK p Q kappa kappaTilde) *
            Real.exp (-kappaTilde * x) := by
    dsimp [lin]
    ring
  calc
    0 ≤ (D * paperSpeedDenominator c kappaTilde - 1 -
          |p.χ| * paperScaledSubsolutionK p Q kappa kappaTilde) *
          Real.exp (-kappaTilde * x) :=
      mul_nonneg hmargin.le (Real.exp_nonneg _)
    _ = lin -
          (1 + |p.χ| *
            paperScaledSubsolutionK p Q kappa kappaTilde) *
            Real.exp (-kappaTilde * x) := hleft
    _ ≤ lin - paperLemma42BadTerm p (q t) W x :=
      sub_le_sub_left hbad lin
    _ ≤ paperWaveOperator p c (q t) W x := hop_lower
