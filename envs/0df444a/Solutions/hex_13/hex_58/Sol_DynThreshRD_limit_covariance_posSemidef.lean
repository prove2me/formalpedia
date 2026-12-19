-- Prove2me | solution 1 for DynThreshRD.limit_covariance_posSemidef
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:29:24.835148+00:00
-- url     : https://prove2.me/submissions/c922f4d1-eaa2-4d70-b767-cc8b377c134f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1e.hex_3c.Thm_DynThreshRD_influence_covariance_limit
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

open DynThreshRD
open scoped Topology

theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    (!![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
         VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  classical
  obtain ⟨hm, hc⟩ := influence_covariance_limit M T γ c f K h Tn hcond
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v
    let u (n : ℕ) := psiN M γ c K (h n) (Tn n) .Y
    let w (n : ℕ) := psiN M γ c K (h n) (Tn n) .A
    let P := law M c
    have hlim := (((hc .Y .Y).const_mul (v 0 ^ 2)).add
      ((hc .Y .A).const_mul (2 * v 0 * v 1))).add ((hc .A .A).const_mul (v 1 ^ 2))
    have hquad : 0 ≤ v 0 ^ 2 * VGH M T γ c f K .Y .Y +
        2 * v 0 * v 1 * VGH M T γ c f K .Y .A + v 1 ^ 2 * VGH M T γ c f K .A .A := by
      apply ge_of_tendsto hlim
      filter_upwards [hm] with n hn
      have yy := (hn .Y).integrable_mul (hn .Y)
      have ya := (hn .Y).integrable_mul (hn .A)
      have aa := (hn .A).integrable_mul (hn .A)
      change Integrable (fun ω => u n ω * u n ω) P at yy
      change Integrable (fun ω => u n ω * w n ω) P at ya
      change Integrable (fun ω => w n ω * w n ω) P at aa
      change 0 ≤ v 0^2 * (∫ ω, u n ω * u n ω ∂P) +
        (2 * v 0 * v 1) * (∫ ω, u n ω * w n ω ∂P) + v 1^2 * (∫ ω, w n ω * w n ω ∂P)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (yy.const_mul _) (ya.const_mul _)]
      have hadd : Integrable (fun a => v 0 ^ 2 * (u n a * u n a) + 2 * v 0 * v 1 * (u n a * w n a)) P :=
        (yy.const_mul _).add (ya.const_mul _)
      rw [← integral_add hadd (aa.const_mul _)]
      apply integral_nonneg
      intro ω
      change 0 ≤ v 0 ^ 2 * (u n ω * u n ω) + 2*v 0*v 1*(u n ω * w n ω) + v 1 ^ 2*(w n ω * w n ω)
      nlinarith only [sq_nonneg (v 0 * u n ω + v 1 * w n ω)]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    linarith only [hquad]
