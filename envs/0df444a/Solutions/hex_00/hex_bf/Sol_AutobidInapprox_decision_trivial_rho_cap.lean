-- Prove2me | solution 1 for AutobidInapprox.decision_trivial_rho_cap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:39:16.022071+00:00
-- url     : https://prove2.me/submissions/92ab92e7-abc6-4db4-9db8-992dea6915e0

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_20.hex_9e.Thm_AutobidInapprox_proposition_2_4_existence
import Theorems.hex_64.hex_41.Thm_AutobidInapprox_poa_two_minus_inv_cap

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ρ : ℝ) (hρ : 2 - 1 / I.M ≤ ρ) :
    (∃ m x, I.IsEquilibrium m x) ∧
      ∀ m x, I.IsEquilibrium m x → I.optAllocWelfare ≤ ρ * I.welfare x := by
  refine ⟨proposition_2_4_existence I hV hNR, fun m x heq => ?_⟩
  have hv : ∀ i j, 0 ≤ I.val i j := hV.1
  have hM1 : 1 ≤ I.M := hV.2.1
  have hM0 : 0 < I.M := by linarith
  have hpoa := poa_two_minus_inv_cap I hv hNR m x heq
  have hw : 0 ≤ I.welfare x := by
    unfold Instance.welfare
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (heq.2.1 i j).1 (hv i j)
  have hρM : 2 * I.M - 1 ≤ ρ * I.M := by
    have := mul_le_mul_of_nonneg_right hρ hM0.le
    have e : (2 - 1 / I.M) * I.M = 2 * I.M - 1 := by field_simp
    linarith
  have key : I.M * I.optAllocWelfare ≤ I.M * (ρ * I.welfare x) := by
    nlinarith [mul_le_mul_of_nonneg_right hρM hw]
  exact le_of_mul_le_mul_left key hM0
