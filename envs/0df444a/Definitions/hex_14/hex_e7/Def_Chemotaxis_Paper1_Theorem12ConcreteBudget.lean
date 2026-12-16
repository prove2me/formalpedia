-- Prove2me | Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
-- name    : Chemotaxis_Paper1_Theorem12ConcreteBudget
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:01.557668+00:00
-- url     : https://prove2.me/theorems/14e70dbd-f20c-5df6-81d0-1b5caf7c4e6c
-- title:
--   Coefficient bounds and speed thresholds for weighted stability
-- statement:
--   Let $M_\chi$ denote the parameter dependent amplitude cap. A derivative bound $L$ is defined as the ratio of a derivative scale to a chemotactic scale $\Delta_{1/6}$ at $\sigma=1/6$. For a general cap $M$, the coefficient bounds consist of an amplitude dependent bound $B_1$, a derivative dependent bound $B_2$ evaluated with derivative inputs $L$ and $1$, and the explicit bounds
--   $$
--   B_3=mM^{m-1}L,\qquad B_4=M^m.
--   $$
--   The collection also introduces a cap dependent resolvent factor $K$. The combined coefficient $A$ is formed from $B_1$, $B_3$ and $K$, whereas $B$ is formed from $M$, all four bounds and $K$. Their concrete values $A_\chi$ and $B_\chi$ use $M=M_\chi$. With $w$ denoting the weight cap, the strengthened derivative threshold and the threshold for placing the cap between the corrected roots are
--   $$
--   \begin{gathered}
--   c_{\mathrm{der}}=\max\left\{\gamma+\Delta_{1/6}+\frac{1}{\gamma+\Delta_{1/6}},\ m|\chi|M_\chi^{m+\gamma-1}+\Delta_{1/6}\right\},\\
--   c_{\mathrm{cap}}=A_\chi+w+\frac{1+B_\chi}{w}.
--   \end{gathered}
--   $$
--   The required speed $c_{\mathrm{req}}$ is the maximum of the original threshold at the current chemotactic parameter, $c_{\mathrm{der}}$, the monotone barrier threshold and $c_{\mathrm{cap}}$. The modified family takes the value $c_{\mathrm{req}}$ at the current parameter and retains the original family at every other argument. The defining formulas for the input scales and several coefficient maps are not supplied. Auxiliary facts state that $M_\chi>0$ implies nonnegativity of $L$, the four concrete bounds, the concrete resolvent factor and both combined coefficients. The modified family at the current parameter equals $c_{\mathrm{req}}$ and is at least $c_{\mathrm{cap}}$.
--
--   These quantities collect the scalar and coefficient requirements for the weighted energy estimate into one speed threshold while retaining the original threshold family away from the current chemotactic parameter.
-- source:
--   Chemotaxis/Paper1/Theorem12ConcreteBudget.lean, lines 20-293, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_45.hex_22.Def_Chemotaxis_Paper1_CStarStarSpecSatisfiable
import Definitions.hex_0c.hex_e9.Def_Chemotaxis_Paper1_Theorem12LogDerivative
import Definitions.hex_3e.hex_6c.Def_Chemotaxis_Paper1_Theorem12RootObstruction
import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
def concreteLu (p : CMParams) : ℝ :=
  remark51MPrime p / remark5ChiSigma p waveSigma
def concreteB1 (p : CMParams) : ℝ :=
  fluxB1Cap p (MChi p)
def concreteB2 (p : CMParams) : ℝ :=
  fluxB2BoundFromDerivativeData p (MChi p) (concreteLu p) 1
def concreteB3 (p : CMParams) : ℝ :=
  p.m * (MChi p) ^ (p.m - 1) * concreteLu p
def concreteB4 (p : CMParams) : ℝ :=
  (MChi p) ^ p.m
def concreteResolverK (p : CMParams) : ℝ :=
  correctedResolverCapFactor p (MChi p)
def commonB1 (p : CMParams) (M : ℝ) : ℝ :=
  fluxB1Cap p M
def commonB2 (p : CMParams) (M : ℝ) : ℝ :=
  fluxB2BoundFromDerivativeData p M (concreteLu p) 1
def commonB3 (p : CMParams) (M : ℝ) : ℝ :=
  p.m * M ^ (p.m - 1) * concreteLu p
def commonB4 (p : CMParams) (M : ℝ) : ℝ :=
  M ^ p.m
def commonResolverK (p : CMParams) (M : ℝ) : ℝ :=
  correctedResolverCapFactor p M
def weightCommonA (p : CMParams) (M : ℝ) : ℝ :=
  weightCorrectedAFromBounds p
    (commonB1 p M) (commonB3 p M)
    (commonResolverK p M)
def weightCommonB (p : CMParams) (M : ℝ) : ℝ :=
  weightCorrectedBFromBounds p M
    (commonB1 p M) (commonB2 p M)
    (commonB3 p M) (commonB4 p M)
    (commonResolverK p M)
def weightConcreteA (p : CMParams) : ℝ :=
  weightCorrectedAFromBounds p
    (concreteB1 p) (concreteB3 p)
    (concreteResolverK p)
def weightConcreteB (p : CMParams) : ℝ :=
  weightCorrectedBFromBounds p (MChi p)
    (concreteB1 p) (concreteB2 p)
    (concreteB3 p) (concreteB4 p)
    (concreteResolverK p)
/-- The right-hand side in the paper's strengthened derivative speed
condition, at `sigma = 1/6`. -/
def remarkSpeedThreshold (p : CMParams) : ℝ :=
  max
    (p.γ + remark5ChiSigma p waveSigma +
      1 / (p.γ + remark5ChiSigma p waveSigma))
    (p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
      remark5ChiSigma p waveSigma)
/-- Exact speed needed to put the weight cap between the corrected roots. -/
def weightConcreteCapThreshold (p : CMParams) : ℝ :=
  weightConcreteA p + stabilityWeightCap p +
    (1 + weightConcreteB p) / stabilityWeightCap p
/-- One concrete corrected speed threshold dominating every scalar and
coefficient requirement in the Section 5 energy calculation. -/
def concreteRequiredSpeed (p : CMParams) : ℝ :=
  max (cStarStarWitness p p.χ)
    (max (remarkSpeedThreshold p)
      (max (waveMonotoneBarrierSpeed p)
        (weightConcreteCapThreshold p)))
/-- Preserve the paper's asymptotic family away from the parameter's actual
`chi`, while raising its value at the actual parameter to the honest
corrected threshold. -/
def correctedCStarStar (p : CMParams) (χ : ℝ) : ℝ :=
  if χ = p.χ then concreteRequiredSpeed p else cStarStarWitness p χ
theorem concreteLu_nonneg
    (p : CMParams) (hM : 0 < MChi p) :
    0 ≤ concreteLu p := by
  unfold concreteLu
  exact div_nonneg (remark51MPrime_nonneg_of_MChi_pos p hM)
    (remark5ChiSigma_nonneg p waveSigma)
theorem concreteBounds_nonneg
    (p : CMParams) (hM : 0 < MChi p) :
    0 ≤ concreteB1 p ∧ 0 ≤ concreteB2 p ∧
      0 ≤ concreteB3 p ∧ 0 ≤ concreteB4 p ∧
      0 ≤ concreteResolverK p := by
  have hM0 : 0 ≤ MChi p := hM.le
  have hLu := concreteLu_nonneg p hM
  have hB1 : 0 ≤ concreteB1 p := by
    exact fluxB1Cap_nonneg p hM0
  have hB2 : 0 ≤ concreteB2 p := by
    exact fluxB2BoundFromDerivativeData_nonneg p
      (MChi p) (concreteLu p) 1
  have hB3 : 0 ≤ concreteB3 p := by
    unfold concreteB3
    exact mul_nonneg
      (mul_nonneg (le_trans zero_le_one p.hm)
        (Real.rpow_nonneg hM0 _)) hLu
  have hB4 : 0 ≤ concreteB4 p := by
    unfold concreteB4
    exact Real.rpow_nonneg hM0 _
  have hK : 0 ≤ concreteResolverK p := by
    unfold concreteResolverK correctedResolverCapFactor
    dsimp only
    positivity
  exact ⟨hB1, hB2, hB3, hB4, hK⟩
theorem weightConcreteAB_nonneg
    (p : CMParams) (hM : 0 < MChi p) :
    0 ≤ weightConcreteA p ∧ 0 ≤ weightConcreteB p := by
  obtain ⟨hB1, hB2, hB3, hB4, hK⟩ :=
    concreteBounds_nonneg p hM
  constructor
  · unfold weightConcreteA weightCorrectedAFromBounds
    positivity
  · unfold weightConcreteB weightCorrectedBFromBounds
    have hM0 : 0 ≤ MChi p := hM.le
    have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
    have hg0 : 0 ≤ p.γ := le_trans zero_le_one p.hγ
    have hpow : 0 ≤ (MChi p) ^ (p.m + p.γ - 1) :=
      Real.rpow_nonneg hM0 _
    positivity
theorem correctedCStarStar_value (p : CMParams) :
    correctedCStarStar p p.χ = concreteRequiredSpeed p := by
  simp [correctedCStarStar]
theorem correctedCStarStar_cap_le (p : CMParams) :
    weightConcreteCapThreshold p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (le_max_right _ _).trans <|
    (le_max_right _ _).trans (le_max_right _ _)
/-- The concrete corrected `A,B` produce the non-vacuous perturbed-root
budget at the concrete threshold family. -/
def weightConcreteStabilityBudget
    (p : CMParams) (hregime : StableWaveParameterRegime p) :
    WaveStabilityBudget p (correctedCStarStar p) :=
  waveStabilityBudget_of_cap_threshold
    (weightConcreteAB_nonneg p hregime.MChi_pos).1
    (weightConcreteAB_nonneg p hregime.MChi_pos).2
    (correctedCStarStar_cap_le p)
@[simp] theorem weightConcreteStabilityBudget_A
    (p : CMParams) (hregime : StableWaveParameterRegime p) :
    (weightConcreteStabilityBudget p hregime).A =
      weightConcreteA p := rfl
@[simp] theorem weightConcreteStabilityBudget_B
    (p : CMParams) (hregime : StableWaveParameterRegime p) :
    (weightConcreteStabilityBudget p hregime).B =
      weightConcreteB p := rfl
end Chemotaxis.Paper1
end
end


