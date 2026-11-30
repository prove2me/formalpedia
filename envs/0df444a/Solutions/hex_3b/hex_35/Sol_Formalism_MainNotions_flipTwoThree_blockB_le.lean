-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.blockB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:30:28.795227+00:00
-- url     : https://prove2.me/submissions/61c6af9d-4c3d-4d97-a143-035913afbbed

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_a8.hex_9c.Thm_Formalism_MainNotions_flipTwoThree_abs_le_exp_log
import Theorems.hex_c0.hex_64.Thm_Formalism_MainNotions_flipTwoThree_pow_eq_exp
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
theorem _root_.solution (D : D7) (u : D.what₂.Word) (Cd : ℝ) (i : ℕ) (s : D.what₂.LL →+* ℂ) (n : D.what₂.Tau → ℕ)
    (hv : 0 ≤ D.host.v) :
    blockB D u Cd i s n ≤ Real.exp (Cd * D.R.f *
        ((D.R.m : ℝ) ^ 2 * D.R.N (i + 1) + (D.R.N i : ℝ) * D.R.N (i + 1)) *
        (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) +
      ((∑ τ, (Real.log (hook (nuLift D u τ i)) - n τ * Real.log (D.gx.Om τ s))) +
        ((((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) * Real.log 4 +
          ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) *
            Real.log (2 + 8 * ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) * D.host.v) +
          Real.log (thetaLocalFactorAtIndex D u i s ^ 2)) +
        ∑ τ, ((D.R.N i : ℝ) * D.R.N (i + 1)) *
          Real.log (2 * Real.exp 1 * max 1 ((n τ : ℝ) / ((D.R.N i : ℝ) * D.R.N (i + 1))))))) := by
  have eH : max (∏ τ, hook (nuLift D u τ i)) 0 ≤ Real.exp (∑ τ, Real.log (hook (nuLift D u τ i))) := by
    refine max_le ?_ (Real.exp_pos _).le
    refine le_trans (le_abs_self _) ?_
    rw [Finset.abs_prod, Real.exp_sum]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun τ _ => abs_le_exp_log _
  have hth : 0 < thetaLocalFactorAtIndex D u i s ^ 2 := by
    unfold thetaLocalFactorAtIndex
    have := D.gx.thOne_pos s
    positivity
  have eS : supB D u Cd i s = Real.exp (Cd * D.R.f *
        ((D.R.m : ℝ) ^ 2 * D.R.N (i + 1) + (D.R.N i : ℝ) * D.R.N (i + 1)) *
        (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) +
        (((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) * Real.log 4 +
          ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) *
            Real.log (2 + 8 * ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) * D.host.v) +
          Real.log (thetaLocalFactorAtIndex D u i s ^ 2))) := by
    unfold supB
    rw [pow_eq_exp (by norm_num : (0 : ℝ) < 4), pow_eq_exp (a := 2 + 8 * _ * D.host.v) (by positivity),
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hth]
    push_cast
    ring_nf
  have eJ : jetF D i n = Real.exp (∑ τ, ((D.R.N i : ℝ) * D.R.N (i + 1)) *
          Real.log (2 * Real.exp 1 * max 1 ((n τ : ℝ) / ((D.R.N i : ℝ) * D.R.N (i + 1))))) := by
    unfold jetF
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [pow_eq_exp (by positivity)]
    push_cast
    ring_nf
  have eO : (∏ τ, D.gx.Om τ s ^ n τ)⁻¹ = Real.exp (-∑ τ, (n τ : ℝ) * Real.log (D.gx.Om τ s)) := by
    rw [Real.exp_neg, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun τ _ => pow_eq_exp (D.gx.Om_pos τ s) _
  unfold blockB
  rw [eS, eJ, eO, ← Real.exp_add, ← Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_right eH (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Finset.sum_sub_distrib]
  exact Real.exp_le_exp.2 (le_of_eq (by ring))
end Formalism.MainNotions.flipTwoThree
