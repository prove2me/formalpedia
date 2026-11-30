-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.dens_le_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:47:03.023515+00:00
-- url     : https://prove2.me/submissions/905991a9-214c-4b16-a1bf-355476d714c5

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_2d.hex_d0.Thm_Formalism_MainNotions_flipTwoThree_dens_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (Th e0 : (Gx D i → ℂ) → ℂ) (κ : ℂ) (n : ℕ) (c : Fin n → ℂ)
    (x : Fin n → Gx D i → ℂ) (h : ∀ z, Th z = κ * ∑ k, c k * flipTwoThree.trans D i s (x k) e0 z) (M : ℝ)
    (hM : ∀ z, dens D i s e0 z ≤ M) (z : Gx D i → ℂ) :
    dens D i s Th z ≤ ‖κ‖ ^ 2 * (∑ k, ‖c k‖) ^ 2 * M := by
  have hM0 : 0 ≤ M := le_trans (by unfold dens; positivity) (hM 0)
  set E := Real.exp (-Real.pi * Hq D i s z) with hE
  have hEp : 0 < E := Real.exp_pos _
  have hk : ∀ k, ‖trans D i s (x k) e0 z‖ ≤ Real.sqrt (M / E) := by
    intro k
    have h1 : dens D i s (flipTwoThree.trans D i s (x k) e0) z ≤ M := by rw [dens_trans]; exact hM _
    unfold dens at h1
    rw [← hE] at h1
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hEp]; exact h1
  have h2 : ‖Th z‖ ≤ ‖κ‖ * ((∑ k, ‖c k‖) * Real.sqrt (M / E)) := by
    rw [h z, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hk k) (norm_nonneg _)
  have h3 : ‖Th z‖ ^ 2 ≤ (‖κ‖ * ((∑ k, ‖c k‖) * Real.sqrt (M / E))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : (‖κ‖ * ((∑ k, ‖c k‖) * Real.sqrt (M / E))) ^ 2 = ‖κ‖ ^ 2 * (∑ k, ‖c k‖) ^ 2 * (M / E) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM0 hEp.le)]; ring
  unfold dens
  rw [← hE]
  calc ‖Th z‖ ^ 2 * E ≤ ‖κ‖ ^ 2 * (∑ k, ‖c k‖) ^ 2 * (M / E) * E :=
        mul_le_mul_of_nonneg_right (h4 ▸ h3) hEp.le
    _ = ‖κ‖ ^ 2 * (∑ k, ‖c k‖) ^ 2 * M := by field_simp
end Formalism.MainNotions.flipTwoThree
