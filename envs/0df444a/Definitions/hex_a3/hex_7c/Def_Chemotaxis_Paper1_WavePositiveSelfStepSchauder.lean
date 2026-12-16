-- Prove2me | Definitions.hex_a3.hex_7c.Def_Chemotaxis_Paper1_WavePositiveSelfStepSchauder
-- name    : Chemotaxis_Paper1_WavePositiveSelfStepSchauder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:11:20.00674+00:00
-- url     : https://prove2.me/theorems/a37cd958-38e5-5eb2-8e62-ced32b4193a7
-- title:
--   Lower-pinned wave profiles and the positive Green self-step
-- statement:
--   This collection introduces a class of bounded, continuous, nonnegative profiles $u$ on $\mathbb R$ lying below the upper wave barrier $U_{\kappa,M}$, above a prescribed lower profile $\phi$, and belonging to $C^1(\mathbb R)$. The class imposes a common global Lipschitz bound. For positive-step scalar data with derivative bound $\Lambda$, the chosen constant is $L_* = \max\{1,\Lambda\}$.
--   $$
--   0\le u(x)\le U_{\kappa,M}(x),\qquad \phi(x)\le u(x),\qquad |u(x)-u(y)|\le L|x-y|\qquad (x,y\in\mathbb R).
--   $$
--   For $L\ge0$, such a profile supplies continuous, nonnegative old-profile data below the upper barrier with local Lipschitz constant $L$. Under the prescribed positive-step conditions on the chemotaxis parameters, wave speed, decay rate, tail cap, and upper level, the collection selects a positive Green step for an admissible frozen profile and an admissible old profile. It also defines the self-step and its profile map by using the same profile in both positions on the class with modulus $L_*$ and the prescribed plateau lower barrier with parameter $D$. The nonnegativity of $L_*$ is an auxiliary fact.
--
--   These objects specify the admissibility conditions and the positive step used in the Schauder formulation of the wave problem.
-- source:
--   Chemotaxis/Paper1/WavePositiveSelfStepSchauder.lean, lines 13-193, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Definitions.hex_b0.hex_d3.Def_Chemotaxis_Paper1_WavePositiveLocalStep
import Definitions.hex_78.hex_ba.Def_Chemotaxis_Paper1_WavePositiveParameters
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
structure InLowerPinnedC1UniformModulusWaveTrap
    (κ M L : ℝ) (φ u : ℝ → ℝ) : Prop where
  bare : InWaveTrapSet κ M u
  modulus : ∀ x y, |u x - u y| ≤ L * |x - y|
  lower : ∀ x, φ x ≤ u x
  contDiff_one : ContDiff ℝ 1 u
def paperPositiveSelfStepModulus
    {p : CMParams} {c D : ℝ} (s : Paper1PositiveLocalStepScalarData p c D) : ℝ :=
  max 1 s.Λ
theorem paperPositiveSelfStepModulus_nonneg
    {p : CMParams} {c D : ℝ} (s : Paper1PositiveLocalStepScalarData p c D) :
    0 ≤ paperPositiveSelfStepModulus s :=
  le_trans zero_le_one (le_max_left 1 s.Λ)
def paperFixedSourceOldData_of_positiveC1Trap
    {κ M L : ℝ} {φ u : ℝ → ℝ} (hL : 0 ≤ L)
    (hu : InLowerPinnedC1UniformModulusWaveTrap κ M L φ u) :
    PaperFixedSourceOldData κ M u :=
  { cont := hu.bare.cunif_bdd.1
    nonneg := hu.bare.nonneg
    le_barrier := hu.bare.le_upperBarrier
    L := L
    L_nonneg := hL
    local_lip := fun x y _ => hu.modulus x y }
/-- Select a genuine positive Green step for arbitrary admissible frozen and
old profiles. -/
noncomputable def paperPositiveSelectedStepData
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (s : Paper1PositiveLocalStepScalarData p c D)
    {u Z : ℝ → ℝ} (hu : InWaveTrapSet (kappa c) (MChi p) u)
    (hZ : PaperFixedSourceOldData (kappa c) (MChi p) Z) :
    PaperLocalFixedStepData p c s.lam (MChi p) (kappa c) s.Λ s.B u Z := by
  let holderKernel := paperFixedSourceMap_holder_kernel_of_oldData
    (p := p) (c := c) (lam := s.lam) (M := MChi p) (κ := kappa c)
    (B := s.B) (u := u) (Z := Z) s.hlam s.hrpκ s.hrmκ hcond.hκ0.le
    (lt_of_lt_of_le zero_lt_one hcond.hM) s.hB hu hZ
  let H : ℝ := Classical.choose holderKernel
  exact Classical.choose (paperPositiveLocalFixedStepData_exists
    p hcond.hχ_nonneg
    (lt_of_lt_of_le hcond.hχ_small (min_le_right _ _)) hcond.hα_eq
    hcond.hκ0 hcond.hκ1 hcond.hM
    (le_of_eq (MChi_eq_rpow_of_chi_nonneg_lt_one p hcond.hχ_nonneg
      (lt_of_lt_of_le hcond.hχ_small
        (le_trans (min_le_left _ _) (by norm_num)))).symm)
    hcond.hc s.hlam s.hrpκ s.hrmκ s.hB hu hZ s.sourceScalar le_rfl s.hΛ)
noncomputable def paperPositiveSelfStepData
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (s : Paper1PositiveLocalStepScalarData p c D)
    {u : ℝ → ℝ}
    (hu : InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
      (paperPositiveSelfStepModulus s)
      (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) u) :
    PaperLocalFixedStepData p c s.lam (MChi p) (kappa c) s.Λ s.B u u :=
  paperPositiveSelectedStepData hcond s hu.bare
    (paperFixedSourceOldData_of_positiveC1Trap
      (paperPositiveSelfStepModulus_nonneg s) hu)
noncomputable def paperPositiveSelfStepMap
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (s : Paper1PositiveLocalStepScalarData p c D) :
    (ℝ → ℝ) → ℝ → ℝ := fun u => by
  classical
  exact if hu : InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
      (paperPositiveSelfStepModulus s)
      (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) u then
    (paperPositiveSelfStepData hcond s hu).fixed.W
  else upperBarrier (kappa c) (MChi p)
end Chemotaxis.Paper1
end
end


