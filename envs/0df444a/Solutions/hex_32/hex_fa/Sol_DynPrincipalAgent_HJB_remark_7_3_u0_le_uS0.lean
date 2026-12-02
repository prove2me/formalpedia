-- Prove2me | solution 1 for DynPrincipalAgent.HJB.remark_7_3_u0_le_uS0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:04:51.838734+00:00
-- url     : https://prove2.me/submissions/3e13dc3b-7251-4f7d-ae82-5b90db312d99

import Theorems.hex_49.hex_8b.Thm_DynPrincipalAgent_HJB_theorem_7_1_growth_upper

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP
open DynPrincipalAgent.HJB

theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (ht : t < M.T) (x : ℝ) (hx : x ≤ M.Lbar θ t)
    (hne : {v : ℝ | ∃ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x η Z J ∧
        (∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → M.R θ s ≤ M.fwd θ t x η Z J s ω) ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)}.Nonempty) :
    sSup {v : ℝ | ∃ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x η Z J ∧
        (∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → M.R θ s ≤ M.fwd θ t x η Z J s ω) ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} ≤
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
  obtain ⟨C, _, hup⟩ := theorem_7_1_growth_upper M.T M.C₀ M.Λ₀
  have hbdd : BddAbove {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by
    refine ⟨C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))), ?_⟩
    rintro v ⟨η, Z, I, hA, hI, rfl⟩
    exact hup M rfl rfl rfl hM S θ t x ht hx η Z hA I hI
  refine csSup_le_csSup hbdd hne ?_
  rintro v ⟨η, Z, J, I, hA, _, hI, rfl⟩
  exact ⟨η, Z, I, ⟨J, hA⟩, hI, rfl⟩

