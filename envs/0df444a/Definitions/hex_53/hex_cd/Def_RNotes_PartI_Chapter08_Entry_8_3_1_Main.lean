-- Prove2me | Definitions.hex_53.hex_cd.Def_RNotes_PartI_Chapter08_Entry_8_3_1_Main
-- name    : RNotes_PartI_Chapter08_Entry_8_3_1_Main
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:34:15.479945+00:00
-- url     : https://prove2.me/theorems/53cdf811-fa4d-539b-adc7-99d257762151
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_3_1_Main
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_3_1_Main` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_3_1_Main of the rnote repository at 10f18208.

import Definitions.hex_50.hex_70.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Main
import Definitions.hex_22.hex_af.Def_RNotes_PartI_Chapter08_Entry_8_3_1_Continuant

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.3.1: Main theorem via regularity assumption

This file contains the main Entry 8.3.1 theorem reduced to Lemma 8.2.6
via the regularity assumption on tail values, specialized to a = omega.
-/

namespace RNotes.PartI.Chapter08.Entry_8_3_1_Main

open Filter
open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.Entry_8_2_2_Main
open RNotes.PartI.Chapter08.Entry_8_3_1_Continuant

/-! ## Step 1: Omega q omega = 0 -/

/-- omega^3 = 1 -/
lemma omega_cubed_eq_one : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed

lemma omega_ne_zero' : omega ≠ 0 := by
  intro h; have := omega_cubed_eq_one; rw [h] at this; norm_num at this

/-- When a = omega, we have Omega q omega = 0 because 1 - omega*omega^2 = 1 - omega^3 = 0. -/
lemma Omega_omega_eq_zero (q : ℂ) (hq : ‖q‖ < 1) (h_denom : qPochInf (omega * q) q ≠ 0) :
    Omega q omega = 0 := by
  unfold Omega
  rw [show 1 - omega * omega ^ 2 = 0 by linear_combination -omega_cubed_eq_one]
  simp

/-! ## Step 2: residueLimit q omega ε = commonLimit q for all ε -/

/-- When a = omega, every residue limit is commonLimit q. -/
lemma residueLimit_omega_eq_commonLimit (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom1 : qPochInf (omega * q) q ≠ 0) (h_denom2 : qPochInf q (q ^ 3) ≠ 0) (ε : ℤ) :
    residueLimit q omega ε = commonLimit q := by
  have hw := omega_ne_zero'
  have hz : omega ^ (ε - 1) ≠ 0 := zpow_ne_zero _ hw
  rw [residueLimit, commonLimit, Omega_omega_eq_zero q hq h_denom1,
    show ε + 1 = (ε - 1) + 2 by ring, zpow_add₀ hw]
  field_simp
  linear_combination (qPochInf (q ^ 2) (q ^ 3) * omega ^ (ε - 1)) * omega_cubed_eq_one

lemma residueLimit_omega_eps_minus_one_eq_commonLimit (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom1 : qPochInf (omega * q) q ≠ 0) (h_denom2 : qPochInf q (q ^ 3) ≠ 0) :
    residueLimit q omega (-1) = commonLimit q :=
  residueLimit_omega_eq_commonLimit q hq h_denom1 h_denom2 _

lemma residueLimit_omega_eps_zero_eq_commonLimit (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom1 : qPochInf (omega * q) q ≠ 0) (h_denom2 : qPochInf q (q ^ 3) ≠ 0) :
    residueLimit q omega 0 = commonLimit q :=
  residueLimit_omega_eq_commonLimit q hq h_denom1 h_denom2 _

lemma residueLimit_omega_eps_one_eq_commonLimit (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom1 : qPochInf (omega * q) q ≠ 0) (h_denom2 : qPochInf q (q ^ 3) ≠ 0) :
    residueLimit q omega 1 = commonLimit q :=
  residueLimit_omega_eq_commonLimit q hq h_denom1 h_denom2 _

/-! ## Step 3: Verify h conditions for a = omega -/

/-- 1 - omega*omega ≠ 0 (needed for h2 in entry_8_2_2_of_regular). -/
lemma one_minus_omega_sq_ne_zero : 1 - omega * omega ≠ 0 := by
  intro h
  apply Entry_8_2_2_Continuant.rVal_ne_sVal
  have h1 : omega = 1 := by
    linear_combination omega_cubed_eq_one + omega * h
  rw [Entry_8_2_2_Continuant.rVal, Entry_8_2_2_Continuant.sVal, h1]
  norm_num

lemma Omega_omega_sub_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom : qPochInf (omega * q) q ≠ 0) (k : ℤ) :
    Omega q omega - omega ^ k ≠ 0 := by
  rw [Omega_omega_eq_zero q hq h_denom, zero_sub, neg_ne_zero]
  exact zpow_ne_zero _ omega_ne_zero'

/-- Omega q omega - omega^(-2) ≠ 0 (needed for h5). -/
lemma Omega_omega_minus_omega_inv_sq_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom : qPochInf (omega * q) q ≠ 0) :
    Omega q omega - omega ^ ((-1 : ℤ) - 1) ≠ 0 :=
  Omega_omega_sub_ne_zero q hq h_denom _

/-- Omega q omega - omega^(-1) ≠ 0 (needed for h6). -/
lemma Omega_omega_minus_omega_inv_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom : qPochInf (omega * q) q ≠ 0) :
    Omega q omega - omega ^ ((0 : ℤ) - 1) ≠ 0 :=
  Omega_omega_sub_ne_zero q hq h_denom _

/-- Omega q omega - omega^0 ≠ 0 (needed for h6'). -/
lemma Omega_omega_minus_one_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (h_denom : qPochInf (omega * q) q ≠ 0) :
    Omega q omega - omega ^ ((1 : ℤ) - 1) ≠ 0 :=
  Omega_omega_sub_ne_zero q hq h_denom _

/-! ## Main theorem: approximant_omega_tendsto with regularity assumption -/

/-- Entry 8.3.1 reduced to Lemma 8.2.6 with explicit regularity assumption.

When a = omega, the full approximant sequence converges to commonLimit q.
This follows from entry_8_2_2_of_regular (which gives three subsequences)
plus the fact that all three residue limits equal commonLimit q when a = omega.
-/
theorem approximant_omega_tendsto_of_regular
    (q : ℂ)
    (hq : ‖q‖ < 1)
    (h_denom1 : qPochInf (omega * q) q ≠ 0)
    (h_denom2 : qPochInf q (q ^ 3) ≠ 0)
    (hreg : ∀ N : ℕ, N ≥ 2 →
      (∀ n : ℕ, n ≤ N - 2 → tail q omega n (N - 1 - n) ≠ 0) ∧
      1 - 1 / tail q omega (N - 2) 1 ≠ 0) :
    Tendsto (fun N : ℕ => approximant q omega N) atTop (nhds (commonLimit q)) := by
  -- Step 1: Get three subsequences from entry_8_2_2_of_regular
  have h_eps_minus_one : Tendsto (fun v : ℕ => approximant q omega (3 * v)) atTop (nhds (residueLimit q omega (-1))) := by
    apply (entry_8_2_2_of_regular q omega hq one_minus_omega_sq_ne_zero h_denom1 h_denom2
      (Omega_omega_minus_omega_inv_sq_ne_zero q hq h_denom1)
      (Omega_omega_minus_omega_inv_ne_zero q hq h_denom1)
      (Omega_omega_minus_one_ne_zero q hq h_denom1)
      hreg).1

  have h_eps_zero : Tendsto (fun v : ℕ => approximant q omega (3 * v + 1)) atTop (nhds (residueLimit q omega 0)) := by
    apply (entry_8_2_2_of_regular q omega hq one_minus_omega_sq_ne_zero h_denom1 h_denom2
      (Omega_omega_minus_omega_inv_sq_ne_zero q hq h_denom1)
      (Omega_omega_minus_omega_inv_ne_zero q hq h_denom1)
      (Omega_omega_minus_one_ne_zero q hq h_denom1)
      hreg).2.1

  have h_eps_one : Tendsto (fun v : ℕ => approximant q omega (3 * v + 2)) atTop (nhds (residueLimit q omega 1)) := by
    apply (entry_8_2_2_of_regular q omega hq one_minus_omega_sq_ne_zero h_denom1 h_denom2
      (Omega_omega_minus_omega_inv_sq_ne_zero q hq h_denom1)
      (Omega_omega_minus_omega_inv_ne_zero q hq h_denom1)
      (Omega_omega_minus_one_ne_zero q hq h_denom1)
      hreg).2.2

  -- Step 2: All three residue limits equal commonLimit q
  have h_res_minus_one : residueLimit q omega (-1) = commonLimit q :=
    residueLimit_omega_eps_minus_one_eq_commonLimit q hq h_denom1 h_denom2
  have h_res_zero : residueLimit q omega 0 = commonLimit q :=
    residueLimit_omega_eps_zero_eq_commonLimit q hq h_denom1 h_denom2
  have h_res_one : residueLimit q omega 1 = commonLimit q :=
    residueLimit_omega_eps_one_eq_commonLimit q hq h_denom1 h_denom2

  -- Step 3: Convert to commonLimit using Tendsto.congr'
  have h_eps_minus_one' : Tendsto (fun v : ℕ => approximant q omega (3 * v)) atTop (nhds (commonLimit q)) := by
    have h : nhds (residueLimit q omega (-1)) = nhds (commonLimit q) := by
      rw [h_res_minus_one]
    rw [h] at h_eps_minus_one
    exact h_eps_minus_one

  have h_eps_zero' : Tendsto (fun v : ℕ => approximant q omega (3 * v + 1)) atTop (nhds (commonLimit q)) := by
    have h : nhds (residueLimit q omega 0) = nhds (commonLimit q) := by
      rw [h_res_zero]
    rw [h] at h_eps_zero
    exact h_eps_zero

  have h_eps_one' : Tendsto (fun v : ℕ => approximant q omega (3 * v + 2)) atTop (nhds (commonLimit q)) := by
    have h : nhds (residueLimit q omega 1) = nhds (commonLimit q) := by
      rw [h_res_one]
    rw [h] at h_eps_one
    exact h_eps_one

  -- Step 4: Three subsequences with same limit ⇒ full sequence converges
  have h_main : Tendsto (fun N : ℕ => approximant q omega N) atTop (nhds (commonLimit q)) := by
    -- Use the fact that every N is of the form 3v, 3v+1, or 3v+2
    -- and all three subsequences converge to the same limit
    refine' Metric.tendsto_atTop.mpr _
    intro ε εpos
    -- Get N values for each subsequence
    have hN1 : ∃ N1, ∀ v ≥ N1, dist (approximant q omega (3 * v)) (commonLimit q) < ε := by
      exact Metric.tendsto_atTop.mp h_eps_minus_one' ε εpos
    have hN2 : ∃ N2, ∀ v ≥ N2, dist (approximant q omega (3 * v + 1)) (commonLimit q) < ε := by
      exact Metric.tendsto_atTop.mp h_eps_zero' ε εpos
    have hN3 : ∃ N3, ∀ v ≥ N3, dist (approximant q omega (3 * v + 2)) (commonLimit q) < ε := by
      exact Metric.tendsto_atTop.mp h_eps_one' ε εpos
    obtain ⟨N1, hN1⟩ := hN1
    obtain ⟨N2, hN2⟩ := hN2
    obtain ⟨N3, hN3⟩ := hN3
    use 3 * max (max N1 N2) N3
    intro N hN
    have h_mod : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
    rcases h_mod with (h_mod | h_mod | h_mod)
    · -- N = 3v case
      have h_v : ∃ v, N = 3 * v := by
        use N / 3
        omega
      obtain ⟨v, hv⟩ := h_v
      have h_v_ge : v ≥ N1 := by
        have : 3 * v ≥ 3 * max (max N1 N2) N3 := by
          rw [hv] at hN
          exact hN
        have : max (max N1 N2) N3 ≥ N1 := by
          have h1 : max N1 N2 ≥ N1 := Nat.le_max_left N1 N2
          have h2 : max (max N1 N2) N3 ≥ max N1 N2 := Nat.le_max_left (max N1 N2) N3
          omega
        omega
      rw [hv]
      exact hN1 v h_v_ge
    · -- N = 3v + 1 case
      have h_v : ∃ v, N = 3 * v + 1 := by
        use (N - 1) / 3
        omega
      obtain ⟨v, hv⟩ := h_v
      have h_v_ge : v ≥ N2 := by
        have : 3 * v + 1 ≥ 3 * max (max N1 N2) N3 := by
          rw [hv] at hN
          exact hN
        have : max (max N1 N2) N3 ≥ N2 := by
          have h1 : max N1 N2 ≥ N2 := Nat.le_max_right N1 N2
          have h2 : max (max N1 N2) N3 ≥ max N1 N2 := Nat.le_max_left (max N1 N2) N3
          omega
        omega
      rw [hv]
      exact hN2 v h_v_ge
    · -- N = 3v + 2 case
      have h_v : ∃ v, N = 3 * v + 2 := by
        use (N - 2) / 3
        omega
      obtain ⟨v, hv⟩ := h_v
      have h_v_ge : v ≥ N3 := by
        have : 3 * v + 2 ≥ 3 * max (max N1 N2) N3 := by
          rw [hv] at hN
          exact hN
        have : max (max N1 N2) N3 ≥ N3 := by
          exact Nat.le_max_right (max N1 N2) N3
        omega
      rw [hv]
      exact hN3 v h_v_ge

  exact h_main

end RNotes.PartI.Chapter08.Entry_8_3_1_Main


