-- Prove2me | Definitions.hex_28.hex_e2.Def_RNotes_P2M_PartI_entry_3_3_1_b1
-- name    : RNotes_P2M_PartI_entry_3_3_1_b1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T20:35:52.640237+00:00
-- url     : https://prove2.me/theorems/28e22813-af79-5343-9308-e01abf8b19f2
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_3_3_1_b1
-- statement:
--   Support module `RNotes.P2M.PartI.entry_3_3_1_b1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_3_3_1_b1 of the rnote repository at f810ff7f026e32b56f9960d07109ffda1a941ea0.

import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_97.hex_47.Def_RNotes_P2M_PartI_theorem_3_4_1_e_aux
import Definitions.hex_b1.hex_48.Def_RNotes_PartII_Chapter08_Entry_8_2_1_Proof
import Definitions.hex_2e.hex_45.Def_RNotes_PartIII_Chapter09_Entry_9_4_2_CircularThreePsiLink
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Definitions.hex_b6.hex_e7.Def_RNotes_P2M_PartI_entry_3_3_1_d1
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_3_1_b1`

Title: Cubic fraction and psi at a cube root.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 94.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

set_option maxHeartbeats 1000000

/-- Product form of the cubic factor: `f(q,q²)·H(q) = ψ(q³)`. -/
private lemma b1_f_mul_H (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.ramanujanTheta q (q^2) * H q =
      RNotes.PartII.Chapter01.Entry_1_6_6.psi (q^3) := by
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q^6‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  set A := RNotes.qPochhammerInfinity (q^3) (q^6)
  set B := RNotes.qPochhammerInfinity (q^6) (q^6)
  set C := RNotes.qPochhammerInfinity (-(q^3)) (q^3)
  set D := RNotes.qPochhammerInfinity q (q^2)
  set E := RNotes.qPochhammerInfinity (-q) q
  set F := RNotes.qPochhammerInfinity (-q) (q^3)
  set G := RNotes.qPochhammerInfinity (-(q^2)) (q^3)
  have hAne : A ≠ 0 := by
    simp only [A]; exact b331_qpi_ne_zero (q^3) (q^6) hq3 hq6
  have hCne : C ≠ 0 := by
    simp only [C]
    exact b331_qpi_ne_zero (-(q^3)) (q^3) (by simpa using hq3) hq3
  have hAB : RNotes.qPochhammerInfinity (q^3) (q^3) = A * B := by
    rw [RNotes.qPochhammerInfinity_even_odd (q^3) (q^3) hq3]
    rw [show (q^3)^2 = q^6 by ring, show q^3 * q^3 = q^6 by ring]
  have hf : RNotes.ramanujanTheta q (q^2) = F * G * (A * B) := by
    have hjtp := p71_jtpPos q hq0 hq 1 2 (by norm_num)
    rw [show q^1 = q by ring, show q^(1+2) = q^3 by norm_num] at hjtp
    rw [hjtp, hAB]
  have hE : E = F * G * C := by
    have hsplit := RNotes.PartI.Chapter03.RRDegreeThreeTheta.qp_split3 (-q) q hq
    rw [show -q * q = -(q^2) by ring, show -q * q^2 = -(q^3) by ring] at hsplit
    simpa only [E, F, G, C] using hsplit
  have hDE : D * E = 1 := by
    have h := b331_euler q hq
    rw [mul_comm] at h
    simpa only [D, E] using h
  have hAC : A * C = 1 := by
    have h := b331_euler (q^3) hq3
    rw [mul_comm] at h
    rw [show (q^3)^2 = q^6 by ring] at h
    simpa only [A, C] using h
  have hDFG : D * F * G = A := by
    have h := hDE
    rw [hE] at h
    rw [← hAC] at h
    have h' : (D * F * G) * C = A * C := by linear_combination h
    exact mul_right_cancel₀ hCne h'
  have hpsi : RNotes.PartII.Chapter01.Entry_1_6_6.psi (q^3) = B * C := by
    rw [RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct (q^3) hq3]
    rw [show (q^3)^2 = q^6 by ring]
  rw [hf, hpsi]
  unfold H
  have hfinal : (A * B * A) / A^3 = B * C := by
    rw [div_eq_iff (pow_ne_zero 3 hAne)]
    rw [show A * B * A = A^2 * B by ring]
    rw [show B * C * A^3 = A^2 * B * (A * C) by ring, hAC]
    ring
  change F * G * (A * B) * (D / A^3) = B * C
  rw [show F * G * (A * B) * (D / A^3) = (A * B * (D * F * G)) / A^3 by ring, hDFG, hfinal]

private lemma b1_summable_thetaPsi (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n * (n + 1) / 2)) := by
  have h := RNotes.summable_thetaNatTerm 1 q hq
  have h' : Summable (fun n : ℕ => RNotes.thetaNatTerm 1 q (n+1)) :=
    h.comp_injective (fun a b hab => Nat.succ.inj hab)
  refine h'.congr ?_
  intro n
  unfold RNotes.thetaNatTerm
  simp only [one_pow, one_mul]
  congr 1
  rw [Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  ring

theorem entry_3_3_1_b1 (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    ((ch03Cubic r) ≠ 0) ∧
    (ch03CubicConverges r) ∧
    ((r * (thetaPsi (r ^ 9))) ≠ 0) ∧
    (Summable (fun j : ℕ => r ^ (j * (j + 1) / 2))) ∧
    (Summable (fun j : ℕ => (r ^ 9) ^ (j * (j + 1) / 2))) ∧
    (1 / ch03Cubic r = thetaPsi r / (r * thetaPsi (r ^ 9)) - 1) := by
  have hd1 := entry_3_3_1_d1 r hr hr0
  have hconv : ch03CubicConverges r := hd1.2.1
  have hGne : ch03Cubic r ≠ 0 := hd1.1
  have hr3 : ‖r^3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hr9 : ‖r^9‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hD2 : thetaPsi r = RNotes.ramanujanTheta (r^3) (r^6) + r * thetaPsi (r^9) :=
    b331_psi_dissection r hr0 hr
  have hD3 : RNotes.ramanujanTheta (r^3) (r^6) * H (r^3) =
      RNotes.PartII.Chapter01.Entry_1_6_6.psi (r^9) := by
    have h := b1_f_mul_H (r^3) hr3 (pow_ne_zero 3 hr0)
    rw [show (r^3)^2 = r^6 by ring, show (r^3)^3 = r^9 by ring] at h
    exact h
  have hpsi9_ne : thetaPsi (r^9) ≠ 0 := by
    rw [b331_psi_eq, RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct (r^9) hr9]
    rw [show (r^9)^2 = r^18 by ring]
    have hr18 : ‖r^18‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
    exact mul_ne_zero (b331_qpi_ne_zero (r^18) (r^18) hr18 hr18)
      (b331_qpi_ne_zero (-(r^9)) (r^9) (by simpa using hr9) hr9)
  have hrpsi9 : r * thetaPsi (r^9) ≠ 0 := mul_ne_zero hr0 hpsi9_ne
  have hS1 : Summable (fun j : ℕ => r ^ (j * (j + 1) / 2)) := b1_summable_thetaPsi r hr
  have hS2 : Summable (fun j : ℕ => (r^9) ^ (j * (j + 1) / 2)) := b1_summable_thetaPsi (r^9) hr9
  have hmain : 1 / ch03Cubic r = thetaPsi r / (r * thetaPsi (r^9)) - 1 := by
    have hD3' : RNotes.ramanujanTheta (r^3) (r^6) * H (r^3) = thetaPsi (r^9) := by
      rw [b331_psi_eq]; exact hD3
    have hHne : H (r^3) ≠ 0 := by
      intro hH
      have hzero : RNotes.ramanujanTheta (r^3) (r^6) * H (r^3) = 0 := by rw [hH, mul_zero]
      rw [hD3'] at hzero
      exact hpsi9_ne hzero
    have hD4 : 1 + 1 / ch03Cubic r = thetaPsi r / (r * thetaPsi (r^9)) := by
      rw [ch03Cubic_eq r hr, hD2]
      have hrH : r * H (r^3) ≠ 0 := mul_ne_zero hr0 hHne
      have hden : r * thetaPsi (r^9) ≠ 0 := hrpsi9
      rw [one_add_div hrH, div_eq_div_iff hrH hden]
      linear_combination (-r) * hD3'
    linear_combination hD4
  exact ⟨hGne, hconv, hrpsi9, hS1, hS2, hmain⟩
end RamanujanLostNotebook.PartI


