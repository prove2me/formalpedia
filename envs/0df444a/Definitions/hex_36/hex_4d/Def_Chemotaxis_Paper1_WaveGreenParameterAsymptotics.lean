-- Prove2me | Definitions.hex_36.hex_4d.Def_Chemotaxis_Paper1_WaveGreenParameterAsymptotics
-- name    : Chemotaxis_Paper1_WaveGreenParameterAsymptotics
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:36.013462+00:00
-- url     : https://prove2.me/theorems/364d2a3f-0179-5239-bc57-829a822953bd
-- title:
--   Large-parameter asymptotics of the Green resolvent
-- statement:
--   For each fixed real $c$, as the resolvent parameter $\lambda$ tends to $+\infty$,
--   $$
--   \delta\longrightarrow+\infty,\qquad r_+\longrightarrow+\infty,\qquad -r_-\longrightarrow+\infty.
--   $$
--   An auxiliary ratio limit states that if a real-valued function $r(\lambda)$ tends to $+\infty$, then for every fixed real $\kappa$ the ratio $r(\lambda)/(r(\lambda)-\kappa)$ tends to $1$. For each fixed pair $c,\kappa\in\mathbb R$, the exponentially weighted derivative-kernel mass tends to $0$ as $\lambda\to+\infty$.
--
--   These auxiliary limits quantify the growth of the characteristic scales and the vanishing of the weighted derivative-kernel coefficient used in the local source estimates.
-- source:
--   Chemotaxis/Paper1/WaveGreenParameterAsymptotics.lean, lines 9-81, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_51.hex_00.Def_Chemotaxis_Paper1_WavePaperRotheConstruction
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The discriminant of the whole-line Green resolvent diverges as the
implicit-step parameter tends to infinity. -/
theorem greenDelta_tendsto_atTop (c : ℝ) :
    Tendsto (fun lam : ℝ => greenDelta c lam) atTop atTop := by
  unfold greenDelta
  refine Real.tendsto_sqrt_atTop.comp ?_
  apply Filter.tendsto_atTop_add_const_left
  exact Filter.tendsto_atTop_atTop.mpr fun b =>
    ⟨b / 4, fun a ha => by linarith⟩
/-- The positive characteristic root diverges with the resolvent parameter. -/
theorem greenRootPlus_tendsto_atTop (c : ℝ) :
    Tendsto (fun lam : ℝ => greenRootPlus c lam) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  rcases (Filter.tendsto_atTop_atTop.mp (greenDelta_tendsto_atTop c))
      (2 * b + c) with ⟨a, ha⟩
  exact ⟨a, fun lam hlam => by
    have := ha lam hlam
    unfold greenRootPlus
    linarith⟩
/-- The magnitude of the negative characteristic root also diverges. -/
theorem neg_greenRootMinus_tendsto_atTop (c : ℝ) :
    Tendsto (fun lam : ℝ => -greenRootMinus c lam) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  rcases (Filter.tendsto_atTop_atTop.mp (greenDelta_tendsto_atTop c))
      (2 * b - c) with ⟨a, ha⟩
  exact ⟨a, fun lam hlam => by
    have := ha lam hlam
    unfold greenRootMinus
    linarith⟩
 theorem root_ratio_tendsto_one
    {r : ℝ → ℝ} (hr : Tendsto r atTop atTop) (κ : ℝ) :
    Tendsto (fun lam => r lam * (r lam - κ)⁻¹) atTop (nhds 1) := by
  have hden : Tendsto (fun lam => r lam - κ) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    rcases (Filter.tendsto_atTop_atTop.mp hr) (b + κ) with ⟨a, ha⟩
    exact ⟨a, fun lam hlam => by linarith [ha lam hlam]⟩
  have hinv : Tendsto (fun lam => (r lam - κ)⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hden
  have hsum : Tendsto (fun lam => 1 + κ * (r lam - κ)⁻¹)
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul κ)
  have hpos : ∀ᶠ lam in atTop, 0 < r lam - κ := by
    rcases (Filter.tendsto_atTop_atTop.mp hden) 1 with ⟨a, ha⟩
    exact eventually_atTop.mpr ⟨a, fun lam hlam =>
      lt_of_lt_of_le zero_lt_one (ha lam hlam)⟩
  refine hsum.congr' ?_
  filter_upwards [hpos] with lam hlam
  field_simp [ne_of_gt hlam]
  ring
/-- The exponentially weighted derivative-kernel mass used by the local
source box tends to zero for large implicit-step parameter. -/
theorem greenWeightedMass1_tendsto_zero (c κ : ℝ) :
    Tendsto (fun lam : ℝ => greenWeightedMass1 c lam κ) atTop (nhds 0) := by
  have hδinv : Tendsto (fun lam : ℝ => (greenDelta c lam)⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (greenDelta_tendsto_atTop c)
  have hp : Tendsto
      (fun lam : ℝ => greenRootPlus c lam * (greenRootPlus c lam - κ)⁻¹)
      atTop (nhds 1) :=
    root_ratio_tendsto_one (greenRootPlus_tendsto_atTop c) κ
  have hm : Tendsto
      (fun lam : ℝ => (-greenRootMinus c lam) *
        ((-greenRootMinus c lam) - κ)⁻¹) atTop (nhds 1) :=
    root_ratio_tendsto_one (neg_greenRootMinus_tendsto_atTop c) κ
  have hprod := hδinv.mul (hp.add hm)
  simpa [greenWeightedMass1, sub_eq_add_neg, add_comm, add_left_comm,
    add_assoc] using hprod
end Chemotaxis.Paper1
end
end


