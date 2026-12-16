-- Prove2me | Definitions.hex_d5.hex_67.Def_Chemotaxis_Paper1_WaveNegativeRotheParameters
-- name    : Chemotaxis_Paper1_WaveNegativeRotheParameters
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:28.230249+00:00
-- url     : https://prove2.me/theorems/d567c2c3-49ab-5940-b4d4-7309d705034f
-- title:
--   Uniform scalar parameters for the whole-line Green step
-- statement:
--   The scalar data consist of $\lambda$, $B$, $\Lambda$, and a comparison constant $C$, all independent of the frozen profile and the previous iterate. They satisfy $\lambda>0$ and $0<\kappa(c)<r_+$, where $r_+$ is the positive characteristic root. For any model parameters and any $D\in\mathbb R$, these data exist whenever
--   $$
--   \alpha\le m+\gamma-1,\qquad \chi\le0,\qquad c_{\mathrm{low}}<c.
--   $$
--
--   The choices accommodate both characteristic-root conditions, the weighted Green derivative bound, and the strict gap required by the maximum principle. The analytic comparison itself remains dependent on the frozen profile.
-- source:
--   Chemotaxis/Paper1/WaveNegativeRotheParameters.lean, lines 24-161, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f0.hex_e9.Def_Chemotaxis_Paper1_NegativeRawWaveDerivativeConsequences
import Definitions.hex_fa.hex_aa.Def_Chemotaxis_Paper1_WaveNegativeSuperBarrier
import Definitions.hex_d2.hex_0f.Def_Chemotaxis_Paper1_WavePinnedStepParameterAsymptotics
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Global scalar choices for every local Green step in the negative headline
branch.  The constants are independent of the frozen profile and the old
iterate; only the comparison/Route-A analytic theorem remains profile-indexed. -/
structure Paper1NegativeLocalStepScalarData
    (p : CMParams) (c D : ℝ) : Type where
  lam : ℝ
  B : ℝ
  Λ : ℝ
  Cmono : ℝ
  hlam : 0 < lam
  hκ : 0 < kappa c
  hrpκ : kappa c < greenRootPlus c lam
  hrmκ : kappa c < -greenRootMinus c lam
  hB : 0 ≤ B
  hΛ : Λ = 2 * (greenDelta c lam)⁻¹ * (B * 1)
  hΛ0 : 0 ≤ Λ
  Cmono_eq : Cmono = paperCmono p (-p.χ) 1 1 2
  Cmono_small : (1 / lam) * Cmono < 1
  lowerRaw_small :
    (1 / lam) *
      paperLowerRawApproxCmono p 1 (negativeBranchTailCap p c) < 1
  pinnedStep_small :
    (1 / lam) *
      paperPinnedStepCmono p c lam 1 (kappa c)
        (negativeBranchTailCap p c) D B < 1
  sourceScalar :
    |(-p.χ * p.m)| * (1 : ℝ) ^ (p.m - 1) * (1 : ℝ) ^ p.γ *
          greenWeightedMass1 c lam (kappa c) * B
      + (1 + |p.χ| * (1 : ℝ) ^ (p.m - 1) * (1 : ℝ) ^ p.γ
          + (1 : ℝ) ^ p.α + |p.χ| * (1 : ℝ) ^ (p.m + p.γ - 1))
      + lam ≤ B
  barrier : PaperUpperBarrierSuperScalarConditions p c (kappa c) 1
/-- Large resolvent parameter simultaneously closes both characteristic-root
conditions, the weighted Green derivative budget, and the Route-A strict
maximum-principle gap. -/
theorem paper1NegativeLocalStepScalarData_exists
    (p : CMParams) {c : ℝ}
    (D : ℝ)
    (hα : p.α ≤ p.m + p.γ - 1) (hχ : p.χ ≤ 0)
    (hc : cStarLower p < c) :
    Nonempty (Paper1NegativeLocalStepScalarData p c D) := by
  let κ : ℝ := kappa c
  let A : ℝ := |(-p.χ * p.m)|
  let C : ℝ := 2 + 2 * |p.χ|
  let Cmono : ℝ := paperCmono p (-p.χ) 1 1 2
  let Cfloor : ℝ :=
    paperLowerRawApproxCmono p 1 (negativeBranchTailCap p c)
  have hmassT : Tendsto
      (fun lam : ℝ => A * greenWeightedMass1 c lam κ) atTop (nhds 0) := by
    simpa [A] using (greenWeightedMass1_tendsto_zero c κ).const_mul A
  have hmass : ∀ᶠ lam in atTop,
      A * greenWeightedMass1 c lam κ < 1 / 2 :=
    hmassT.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hrp : ∀ᶠ lam in atTop, κ < greenRootPlus c lam :=
    (greenRootPlus_tendsto_atTop c).eventually_gt_atTop κ
  have hrm : ∀ᶠ lam in atTop, κ < -greenRootMinus c lam :=
    (neg_greenRootMinus_tendsto_atTop c).eventually_gt_atTop κ
  have hlamLarge : ∀ᶠ lam : ℝ in atTop,
      max (max Cmono Cfloor) 0 < lam :=
    eventually_gt_atTop (max (max Cmono Cfloor) 0)
  have hpinned : ∀ᶠ lam : ℝ in atTop,
      (1 / lam) *
        paperPinnedStepCmono p c lam 1 (kappa c)
          (negativeBranchTailCap p c) D (2 * (C + lam)) < 1 :=
    (paperPinnedStepCmono_large_source_tendsto_zero
      p c 1 (kappa c) (negativeBranchTailCap p c) D C).eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨lam, hmassLam, hrpLam, hrmLam, hlamLarge, hpinnedLam⟩ :=
    (hmass.and (hrp.and (hrm.and (hlamLarge.and hpinned)))).exists
  have hlam : 0 < lam :=
    lt_of_le_of_lt (le_max_right (max Cmono Cfloor) 0) hlamLarge
  have hCmonoLam : Cmono < lam :=
    lt_of_le_of_lt
      (le_trans (le_max_left Cmono Cfloor)
        (le_max_left (max Cmono Cfloor) 0)) hlamLarge
  have hCfloorLam : Cfloor < lam :=
    lt_of_le_of_lt
      (le_trans (le_max_right Cmono Cfloor)
        (le_max_left (max Cmono Cfloor) 0)) hlamLarge
  have hsmall : (1 / lam) * Cmono < 1 := by
    rw [one_div_mul_eq_div]
    exact (div_lt_one hlam).2 hCmonoLam
  have hfloorSmall : (1 / lam) * Cfloor < 1 := by
    rw [one_div_mul_eq_div]
    exact (div_lt_one hlam).2 hCfloorLam
  let B : ℝ := 2 * (C + lam)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hmass0 :
      0 ≤ A * greenWeightedMass1 c lam κ := by
    exact mul_nonneg (abs_nonneg _)
      (greenWeightedMass1_nonneg hlam hrpLam hrmLam)
  have hsource :
      A * greenWeightedMass1 c lam κ * B + C + lam ≤ B := by
    have hmul :
        A * greenWeightedMass1 c lam κ * B ≤ (1 / 2 : ℝ) * B :=
      mul_le_mul_of_nonneg_right hmassLam.le hB
    dsimp [B]
    nlinarith
  let Λ : ℝ := 2 * (greenDelta c lam)⁻¹ * (B * 1)
  have hΛ0 : 0 ≤ Λ := by
    dsimp [Λ]
    exact mul_nonneg
      (mul_nonneg zero_le_two
        (inv_nonneg.mpr (greenDelta_pos (c := c) hlam).le))
      (mul_nonneg hB zero_le_one)
  refine
    ⟨{ lam := lam
       B := B
       Λ := Λ
       Cmono := Cmono
       hlam := hlam
       hκ := kappa_pos_of_cStarLower_lt hc
       hrpκ := hrpLam
       hrmκ := hrmLam
       hB := hB
       hΛ := rfl
       hΛ0 := hΛ0
       Cmono_eq := rfl
       Cmono_small := hsmall
       lowerRaw_small := by simpa [Cfloor] using hfloorSmall
       pinnedStep_small := by simpa [B] using hpinnedLam
       sourceScalar := ?_
       barrier :=
         paperUpperBarrierSuperScalarConditions_one_of_cStarLower_lt
           p hχ hα hc }⟩
  simp only [Real.one_rpow, mul_one]
  change A * greenWeightedMass1 c lam κ * B +
      (1 + |p.χ| + 1 + |p.χ|) + lam ≤ B
  rw [show 1 + |p.χ| + 1 + |p.χ| = C by
    dsimp [C]
    ring]
  exact hsource
end Chemotaxis.Paper1
end
end


