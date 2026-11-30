-- Prove2me | solution 1 for section5_qex_orientation_vote_margin
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:37:12.070217+00:00
-- url     : https://prove2.me/submissions/02aa680c-e18a-4f20-b5f3-300c0c6c4920

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma
import Definitions.hex_66.hex_25.Def_Section5Verified_Section5PhaseStateError
import Mathlib
import Theorems.hex_75.hex_90.Thm_section5_gaussian_disagreement_proved
import Theorems.hex_24.hex_76.Thm_section5_ideal_phase_distance_sq
import Theorems.hex_6f.hex_17.Thm_section5_normalized_phase_distance_eq_qex
import Theorems.hex_3d.hex_f8.Thm_section5_orientation_phase_error_small
import Theorems.hex_4e.hex_62.Thm_section5_qex_phase_disagreement
section
set_option autoImplicit false

open MeasureTheory QAlgorithms QuantumLTF.Example QuantumLTF.Membership

/-! Sharper single-vote bounds leave an explicit error budget for bounded-precision
coordinate comparison. -/

theorem section5_close_ideal_phase_distance_sharp {n : ℕ} (w u : EuclideanSpace ℝ (Fin n))
    (hw : ‖w‖=1) (hu : ‖u‖=1) (hclose : ‖w-u‖ ≤ 1/6) :
    ‖(section5_ideal_phase_memLp w).toLp (section5_ideal_phase_state w)-
      (section5_ideal_phase_memLp u).toLp (section5_ideal_phase_state u)‖ ≤ 7/12 := by
  have h := (section5_gaussian_disagreement_proved w u hw hu 0 0).1
  simp only [sub_self,abs_zero,zero_div,add_zero] at h
  have hsq := section5_ideal_phase_distance_sq w u
  nlinarith [norm_nonneg ((section5_ideal_phase_memLp w).toLp (section5_ideal_phase_state w)-
    (section5_ideal_phase_memLp u).toLp (section5_ideal_phase_state u))]






end
set_option autoImplicit false
open MeasureTheory QAlgorithms QuantumLTF.Example QuantumLTF.Membership
theorem solution (n q : ℕ) (hn : 1 ≤ n) (hq : 0 < q)
    (hgrid : 1073741824*(n:ℝ)^2 ≤ (2:ℝ)^q)
    (w u : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1) (hu : ‖u‖=1) (hclose : ‖w-u‖ ≤ 1/6) :
    (∑ z : Qubits (n*q),
      if ltf w 0 (gridPoint z) ≠ ltf u 0 (gridPoint z) then
        gridWeight z/(∑ x : Qubits (n*q), gridWeight x) else 0) ≤ 7/32 := by
  have hgrid' : 1073741824*(n:ℝ)^2 ≤ ((2^q:ℕ):ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hgrid
  let ψw := NormedSpace.normalize ((section5_sampled_phase_memLp w (2^q) (Nat.two_pow_pos q)).toLp
    (section5_sampled_phase_state w (2^q)))
  let ψu := NormedSpace.normalize ((section5_sampled_phase_memLp u (2^q) (Nat.two_pow_pos q)).toLp
    (section5_sampled_phase_state u (2^q)))
  let φw := (section5_ideal_phase_memLp w).toLp (section5_ideal_phase_state w)
  let φu := (section5_ideal_phase_memLp u).toLp (section5_ideal_phase_state u)
  have hwerror : ‖ψw-φw‖ ≤ 1/6 := section5_orientation_phase_error_small n (2^q) hn
    (Nat.two_pow_pos q) hgrid' w hw
  have huerror : ‖ψu-φu‖ ≤ 1/6 := section5_orientation_phase_error_small n (2^q) hn
    (Nat.two_pow_pos q) hgrid' u hu
  have hideal : ‖φw-φu‖ ≤ 7/12 := section5_close_ideal_phase_distance_sharp w u hw hu hclose
  have hnorm : ‖ψw-ψu‖ ≤ 11/12 := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub ψw φw ψu
    have h2 := norm_sub_le_norm_sub_add_norm_sub φw φu ψu
    rw [norm_sub_rev φu ψu] at h2
    linarith
  have hnorm' : ‖section5_qex_phase_input w q-section5_qex_phase_input u q‖ ≤ 11/12 := by
    rw [← section5_normalized_phase_distance_eq_qex w u hq]
    exact hnorm
  have heq := section5_qex_phase_disagreement (q := q) w u
  nlinarith [sq_nonneg (‖section5_qex_phase_input w q-section5_qex_phase_input u q‖-11/12),
    norm_nonneg (section5_qex_phase_input w q-section5_qex_phase_input u q)]
