-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.provedLocal_of_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:44:49.773456+00:00
-- url     : https://prove2.me/submissions/df796e2e-f98c-4b7d-9c08-90717bff75b0

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Theorems.hex_01.hex_52.Thm_Formalism_MainNotions_N_LocalShareBounds_locShare_le_one
import Theorems.hex_b3.hex_1c.Thm_Formalism_MainNotions_N_LocalShareBounds_ranks_facts
import Theorems.hex_6d.hex_3d.Thm_Formalism_MainNotions_N_LocalShareBounds_Wk_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable {D : D7}
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution (hW : PropW D) {eV : VecAt D} {CL : ℝ} (hCL : 0 ≤ CL) (hL : lawL D eV CL)
    (hA : TieAdmG D) (hr : ∀ k, (D.R.r : ℝ) ^ 2 ≤ 1 / ((CL + 1) * 2 ^ 12) * D.host.g k) :
    LocalShareBound D eV (10 ^ 10) (1 / 5) 0 := by
  have hlogs : ∀ i : Fin 2, 0 ≤ Real.log (D.host.g i) := fun i =>
    Real.log_nonneg (by exact_mod_cast (D.host.g_prime i).one_lt.le)
  have hbr : ∀ c : ℝ, Real.exp (-(c * D.R.f / Real.log D.R.r)) ≤ br2 D c 0 := by
    intro c
    unfold br2
    have h1 : 0 ≤ ∑ i : Fin 2, (D.R.f : ℝ) * (D.R.r : ℝ) ^ 5 * Real.log (D.host.g i) *
        (D.host.g i : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_nonneg fun i _ => by have := hlogs i; positivity
    have h2 : (0 : ℝ) ≤ (D.R.f : ℝ) * D.R.m / ((min D.host.q D.host.d : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ (D.R.r : ℝ) * (7 / 8 + 0) ^ D.R.f := by positivity
    linarith
  have hb0 : 0 ≤ br2 D (1 / 5) 0 := le_trans (Real.exp_pos _).le (hbr (1 / 5))
  intro k S hS
  by_cases hr100 : (100 : ℝ) ≤ D.R.r
  · have hpos : (0 : ℝ) < (CL + 1) * 2 ^ 12 := by positivity
    have h := hr k
    have hg' : (D.R.r : ℝ) ^ 2 * ((CL + 1) * 2 ^ 12) ≤ D.host.g k := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos] at h
      exact h
    have hr2 : (1 : ℝ) ≤ (D.R.r : ℝ) ^ 2 := by nlinarith
    have hg12 : (2 : ℝ) ^ 12 ≤ D.host.g k := by nlinarith
    have hCLg : CL * (D.R.r : ℝ) ^ 2 ≤ D.host.g k := by nlinarith
    have h100 : 100 ≤ D.R.r := by exact_mod_cast hr100
    have hg12n : 2 ^ 12 ≤ D.host.g k := by exact_mod_cast hg12
    have h1 := hW eV CL hCL hL hA h100 k hg12n S hS
    have h2 := Wk_le D CL k hCL hr100 hg12 hCLg
    linarith
  · push_neg at hr100
    have hrf := ranks_facts D
    have hr6 : (6 : ℝ) ≤ D.R.r := by exact_mod_cast hrf.2.2.2
    have hf : (D.R.f : ℝ) ≤ D.R.r := by exact_mod_cast hrf.1
    have he1 := Real.exp_one_lt_d9
    have hlogr : 1 ≤ Real.log D.R.r := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    have hq : 1 / 5 * (D.R.f : ℝ) / Real.log D.R.r ≤ 20 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have he : Real.exp (-20) ≤ Real.exp (-(1 / 5 * (D.R.f : ℝ) / Real.log D.R.r)) := Real.exp_le_exp.2 (by linarith)
    have he20 : 1 ≤ (10 : ℝ) ^ 10 * Real.exp (-20) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
      have h1 : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc Real.exp 1 ^ 20 ≤ (2.7182818286 : ℝ) ^ 20 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 20
        _ ≤ 10 ^ 10 := by norm_num
    have hb := hbr (1 / 5)
    calc locShare D eV k S ≤ 1 := locShare_le_one eV CL hL k S
      _ ≤ (10 : ℝ) ^ 10 * Real.exp (-20) := he20
      _ ≤ 10 ^ 10 * br2 D (1 / 5) 0 := by nlinarith
end Formalism.MainNotions.N.LocalShareBounds
