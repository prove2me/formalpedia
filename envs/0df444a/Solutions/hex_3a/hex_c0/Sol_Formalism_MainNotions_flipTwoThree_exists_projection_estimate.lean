-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.exists_projection_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:07:25.405244+00:00
-- url     : https://prove2.me/submissions/c3b32b84-e266-46d0-89ec-39b0291293e1

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_6b.hex_00.Thm_Formalism_MainNotions_flipTwoThree_b_useN
import Theorems.hex_33.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_nums
import Theorems.hex_bc.hex_6d.Thm_Formalism_MainNotions_flipTwoThree_b_mem_tops
import Theorems.hex_0d.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_b_card_tops
import Theorems.hex_e3.hex_d4.Thm_Formalism_MainNotions_flipTwoThree_b_log_spread
import Theorems.hex_08.hex_f1.Thm_Formalism_MainNotions_flipTwoThree_b_opSq_le_ptB
import Theorems.hex_f9.hex_f2.Thm_Formalism_MainNotions_flipTwoThree_b_ptB_le
import Theorems.hex_3d.hex_2d.Thm_Formalism_MainNotions_flipTwoThree_half_mul_succ_le_mul_of_odd
import Theorems.hex_f3.hex_0d.Thm_Formalism_MainNotions_flipTwoThree_b_deg_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (Cn : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x : ℝ), ConditionalProjectionOperatorEstimate D Cn C x := by
  classical
  by_cases hCn : 0 ≤ Cn
  swap
  · refine ⟨0, fun D x _ u b L b' Sc eta hn => absurd (b_nums hn).2.1 hCn⟩
  have hlog : 0 ≤ Real.log (Cn + 4) := Real.log_nonneg (by linarith)
  obtain ⟨C, hC0, hC⟩ := b_useN (Cn + (Real.log (Cn + 4) + 1)) Cn (by linarith)
  refine ⟨C + 1, fun D x h6 u b L b' Sc eta hn hw hs hB hP s => ?_⟩
  obtain ⟨hL1, -, hb4, hbb, hN, hsm, hL, h8⟩ := b_nums hn
  have hSc : 1 ≤ Sc := hn.2.2.2.2.2.2.1
  have heta : 1 ≤ eta := hn.2.2.2.2.2.2.2.1
  have hmt : (0 : ℝ) ≤ D.R.m * D.R.t := by positivity
  set c0 : ℝ := (((D.R.m * (D.R.t + 1) / 2 : ℕ) : ℤ) : ℝ) with hc0
  have hc0n : 0 ≤ c0 := by rw [hc0]; positivity
  have hc0m : c0 ≤ D.R.m * D.R.t := half_mul_succ_le_mul_of_odd D.R
  refine le_trans (b_opSq_le_ptB D h6 u hP s) (le_trans (b_ptB_le D u Cn hB) (Real.exp_le_exp.2 ?_))
  have key := hC D.what₂.Tau (tops D) (D.R.N D.R.m) ((D.fm u).lam D.R.m) (D.fm u).sg (aT D u) (bT D u)
    b' L (Real.log (Tu D u)) eta Sc (D.R.m * D.R.t) _ (D.R.N_pos _) hL1 (Real.log_natCast_nonneg _) (by linarith)
    (by linarith) (by linarith) hmt hs.1
    (fun τ => le_trans (b_log_spread hn hw τ) (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
    (fun τ hτ => ((hw τ).2.1 ((b_mem_tops D τ).1 hτ)).2.2.2.1.le)
    (fun τ hτ => ((hs.2 τ).1 ((b_mem_tops D τ).1 hτ)).1)
    (fun τ hτ => ((hs.2 τ).2.1 (fun h => hτ ((b_mem_tops D τ).2 h))).1)
    (fun τ => (hs.2 τ).2.2)
    (fun τ hτ => by
      have h1 := abs_le.1 ((hs.2 τ).1 ((b_mem_tops D τ).1 hτ)).2
      have h2 : Cn * (Sc + eta + D.R.m * D.R.t) ≤ (Cn + (Real.log (Cn + 4) + 1)) * (Sc + eta + D.R.m * D.R.t) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 := h1.1
      rw [b_deg_eq] at h3
      linarith)
    (fun τ hτ => by
      have h1 := ((hs.2 τ).2.1 (fun h => hτ ((b_mem_tops D τ).2 h))).2
      have h2 : Cn * ((D.R.m : ℝ) * D.R.t) ≤ (Cn + (Real.log (Cn + 4) + 1)) * ((D.R.m : ℝ) * D.R.t) :=
        mul_le_mul_of_nonneg_right (by linarith) hmt
      rw [b_deg_eq] at h1
      linarith)
    le_rfl
  rw [b_card_tops, D.what₂.card_Tau, neg_mul, Finset.sum_mul] at key
  have hsum : ∑ τ, (-((D.fm u).deg τ : ℝ) * Real.log (Tu D u) +
        Cn * D.R.N D.R.m * Real.log (((D.fm u).lam D.R.m τ).spread : ℝ) *
          (∑ i, ((min (leng ((D.fm u).lam D.R.m τ) i) (interlacingGapSum ((D.fm u).lam D.R.m τ) ((D.fm u).sg τ)) : ℤ) : ℝ)) +
        Real.log (dimV ((D.fm u).lam D.R.m τ).w)) =
      ∑ τ, (-((∑ i, ((D.fm u).lam D.R.m τ).w i - ∑ i, ((D.fm u).sg τ).w i : ℤ) : ℝ) * Real.log (Tu D u) +
        Cn * D.R.N D.R.m * Real.log (((D.fm u).lam D.R.m τ).spread : ℝ) *
          (∑ i, ((min (leng ((D.fm u).lam D.R.m τ) i) (interlacingGapSum ((D.fm u).lam D.R.m τ) ((D.fm u).sg τ)) : ℤ) : ℝ)) +
        Real.log (dimV ((D.fm u).lam D.R.m τ).w)) + (D.R.f : ℝ) * (c0 * Real.log (Tu D u)) := by
    rw [← D.what₂.card_Tau, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [b_deg_eq]
    ring
  rw [hsum]
  have hlT : 0 ≤ Real.log (Tu D u : ℝ) := Real.log_natCast_nonneg _
  have hNL : 0 ≤ (D.R.N D.R.m : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have e1 : c0 * Real.log (Tu D u) ≤ (eta + 3 * Sc + D.R.m * D.R.t) * (Real.log (Tu D u) + D.R.N D.R.m * L) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hlT)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have e2 := mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg D.R.f : (0 : ℝ) ≤ (D.R.f : ℝ))
  have p1 : 0 ≤ (D.host.TT.card : ℝ) * b' * (Real.log (Tu D u) + D.R.N D.R.m * L) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  have p3 : 0 ≤ (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by linarith)
  linarith
end Formalism.MainNotions.flipTwoThree
