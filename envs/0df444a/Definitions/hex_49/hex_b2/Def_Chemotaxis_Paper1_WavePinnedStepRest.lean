-- Prove2me | Definitions.hex_49.hex_b2.Def_Chemotaxis_Paper1_WavePinnedStepRest
-- name    : Chemotaxis_Paper1_WavePinnedStepRest
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:24:56.687616+00:00
-- url     : https://prove2.me/theorems/49b24f45-dd9b-5bbd-81dc-6b6a07d86f2e
-- title:
--   Successor order bounds from an established lower pin
-- statement:
--   Let $Z_0$ be a smooth lower-pinned old profile on $\mathbb R$ and let $Z_1$ be its local Green successor under the successor comparison hypotheses. The displayed restrictions include $\lambda>0$, $\kappa<r_+$, and $\kappa<-r_-$, where $r_+$ and $r_-$ are the positive and negative Green roots. With $\underline U_{\mathrm{raw}}$ denoting the unmodified lower barrier, the two order conclusions are
--   $$
--   \underline U_{\mathrm{raw}}(x)\le Z_1(x)\le Z_0(x)\qquad\text{for every }x\in\mathbb R.
--   $$
--   The remaining hypotheses are not shown in the excerpt.
--
--   The two comparisons furnish the lower-barrier bound and the order relative to the old iterate for steps after the first smooth lower-pinned step. They do not address the initial kinked profile.
-- source:
--   Chemotaxis/Paper1/WavePinnedStepRest.lean, lines 12-56, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_18.Def_Chemotaxis_Paper1_WaveLocalStepPositivity
import Definitions.hex_9b.hex_d1.Def_Chemotaxis_Paper1_WavePinnedStepComparison
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- After one lower-pinned smooth step is available, the next genuine local
Green step automatically has both order fields required by the Route-A orbit.
This closes every successor beyond the kinked seed. -/
theorem PaperLocalFixedStepData.rest_of_lowerPinned_old
    {p : CMParams} {c lam M κ κtilde D Λ B Cmono : ℝ}
    {u Z₀ : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D) (hM : 0 < M) (hB : 0 ≤ B)
    (hu : InMonotoneWaveTrapSet κ M u)
    (hbox : PaperFrozenEllipticSourceBox p κ M)
    (hχ : p.χ ≤ 0)
    (hpinnedSmall :
      (1 / lam) * paperPinnedStepCmono p c lam M κ κtilde D B < 1)
    (hrouteSmall : (1 / lam) * Cmono < 1)
    (hrouteCmono :
      paperCmono p (-p.χ) M (M ^ p.γ) (2 * M ^ p.γ) ≤ Cmono)
    (dOld : PaperLocalFixedStepData p c lam M κ Λ B u Z₀)
    (hOldPinned : InLowerPinnedMonotoneTrap κ M
      (lowerBarrierRaw κ κtilde D) dOld.fixed.W)
    (hOldSuper : ∀ x, paperWaveOperator p c u dOld.fixed.W x ≤ 0)
    (dNew : PaperLocalFixedStepData p c lam M κ Λ B u dOld.fixed.W) :
    PaperLocalFixedStepRestData p c lam M κ Λ B u dOld.fixed.W dNew := by
  have hDpos : 0 < D := hD
  have hOldPos : ∀ x, 0 < dOld.fixed.W x := by
    intro x
    exact lt_of_lt_of_le
      (lowerBarrierPlateau_pos hκ hgap hDpos x)
      (plateau_le_of_lowerPinnedRaw hOldPinned x)
  have hOldOne : ContDiff ℝ 1 dOld.fixed.W :=
    (dOld.contDiff_two hlam).of_le (by norm_num)
  refine
    { le_old := PaperLocalFixedStepData.le_old_of_lowerPinned_old
        (p := p) (c := c) (lam := lam) (M := M) (κ := κ)
        (κtilde := κtilde) (D := D) (Λ := Λ) (B := B)
        (u := u) (Z₀ := Z₀)
        hlam hrpκ hrmκ hκ hgap hD hM hB hu hbox hχ hpinnedSmall
        dOld (fun x => plateau_le_of_lowerPinnedRaw hOldPinned x)
        hOldSuper dNew
      anti := ?_ }
  exact dNew.antitone_of_old_pos_contDiff_one
    hlam hu hbox hχ hrouteSmall hrouteCmono
      hOldOne hOldPos hOldPinned.bare.antitone
end Chemotaxis.Paper1
end
end


