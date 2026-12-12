-- Prove2me | solution 1 for SandpileSharpHessianExt.anisotropic_lemma2_impossibility_discLap2D
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:17:50.989004+00:00
-- url     : https://prove2.me/submissions/c8940de7-7e23-4f11-a83a-21884fd10abb

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_7a.hex_52.Thm_SandpileSharpHessianExt_anisotropic_lemma2_impossibility

open SandpileSharpHessianExt

theorem solution
    (S α β γ b1 b2 : Int)
    (hS : 1 ≤ S)
    (hb1_lo : -S ≤ 2 * b1) (hb1_hi : 2 * b1 ≤ S)
    (hb2_lo : -S ≤ 2 * b2) (hb2_hi : 2 * b2 ≤ S)
    (h_alpha : -S < 2 * α)
    (h_gamma : -S < 2 * γ)
    (h_diag_plus : -2 * S < α + γ + 2 * β)
    (h_diag_minus : 0 < α + γ - 2 * β)
    (g : Int × Int → Int)
    (hg0 : g (0, 0) = 0)
    (hsup : ∀ p : Int × Int, p.1 * p.1 + p.2 * p.2 ≤ 1 → discLap2D g p ≤ 0)
    (hlb : ∀ p : Int × Int, p.1 * p.1 + p.2 * p.2 ≤ 4 → quadForm2D α β γ b1 b2 p ≤ 2 * S * g p) :
    False := by
  have ha01 : (0 : Int) + 1 = 1 := rfl
  have hs01 : (0 : Int) - 1 = -1 := rfl
  have ha11 : (1 : Int) + 1 = 2 := rfl
  have hs11 : (1 : Int) - 1 = 0 := rfl
  have ham11 : (-1 : Int) + 1 = 0 := rfl
  have hsm11 : (-1 : Int) - 1 = -2 := rfl
  have hs0 : g (1, 0) + g (-1, 0) + g (0, 1) + g (0, -1) ≤ 4 * g (0, 0) := by
    have h := hsup (0, 0) (by decide); dsimp only [discLap2D] at h; rw [ha01, hs01] at h; omega
  have hs10 : g (0, 0) + g (2, 0) + g (1, 1) + g (1, -1) ≤ 4 * g (1, 0) := by
    have h := hsup (1, 0) (by decide); dsimp only [discLap2D] at h; rw [ha11, hs11, ha01, hs01] at h; omega
  have hsm10 : g (0, 0) + g (-2, 0) + g (-1, 1) + g (-1, -1) ≤ 4 * g (-1, 0) := by
    have h := hsup (-1, 0) (by decide); dsimp only [discLap2D] at h; rw [ham11, hsm11, ha01, hs01] at h; omega
  have hs01_ : g (0, 0) + g (1, 1) + g (-1, 1) + g (0, 2) ≤ 4 * g (0, 1) := by
    have h := hsup (0, 1) (by decide); dsimp only [discLap2D] at h; rw [ha01, hs01, ha11, hs11] at h; omega
  have hs0m1 : g (0, 0) + g (1, -1) + g (-1, -1) + g (0, -2) ≤ 4 * g (0, -1) := by
    have h := hsup (0, -1) (by decide); dsimp only [discLap2D] at h; rw [ha01, hs01, ham11, hsm11] at h; omega
  have q10 : α + 2 * b1 ≤ 2 * S * g (1, 0) := by
    have h := hlb (1, 0) (by decide); dsimp only [quadForm2D] at h; omega
  have qm10 : α - 2 * b1 ≤ 2 * S * g (-1, 0) := by
    have h := hlb (-1, 0) (by decide); dsimp only [quadForm2D] at h; omega
  have q01 : γ + 2 * b2 ≤ 2 * S * g (0, 1) := by
    have h := hlb (0, 1) (by decide); dsimp only [quadForm2D] at h; omega
  have q0m1 : γ - 2 * b2 ≤ 2 * S * g (0, -1) := by
    have h := hlb (0, -1) (by decide); dsimp only [quadForm2D] at h; omega
  have q1m1 : α - 2 * β + γ + 2 * b1 - 2 * b2 ≤ 2 * S * g (1, -1) := by
    have h := hlb (1, -1) (by decide); dsimp only [quadForm2D] at h; omega
  have qm11 : α - 2 * β + γ - 2 * b1 + 2 * b2 ≤ 2 * S * g (-1, 1) := by
    have h := hlb (-1, 1) (by decide); dsimp only [quadForm2D] at h; omega
  have q11 : α + 2 * β + γ + 2 * b1 + 2 * b2 ≤ 2 * S * g (1, 1) := by
    have h := hlb (1, 1) (by decide); dsimp only [quadForm2D] at h; omega
  have qm1m1 : α + 2 * β + γ - 2 * b1 - 2 * b2 ≤ 2 * S * g (-1, -1) := by
    have h := hlb (-1, -1) (by decide); dsimp only [quadForm2D] at h; omega
  have q20 : 4 * α + 4 * b1 ≤ 2 * S * g (2, 0) := by
    have h := hlb (2, 0) (by decide); dsimp only [quadForm2D] at h; omega
  have qm20 : 4 * α - 4 * b1 ≤ 2 * S * g (-2, 0) := by
    have h := hlb (-2, 0) (by decide); dsimp only [quadForm2D] at h; omega
  have q02 : 4 * γ + 4 * b2 ≤ 2 * S * g (0, 2) := by
    have h := hlb (0, 2) (by decide); dsimp only [quadForm2D] at h; omega
  have q0m2 : 4 * γ - 4 * b2 ≤ 2 * S * g (0, -2) := by
    have h := hlb (0, -2) (by decide); dsimp only [quadForm2D] at h; omega
  exact anisotropic_lemma2_impossibility S α β γ b1 b2 hS hb1_lo hb1_hi hb2_lo hb2_hi
    h_alpha h_gamma h_diag_plus h_diag_minus g hg0
    hs0 hs10 hsm10 hs01_ hs0m1 q10 qm10 q01 q0m1 q1m1 qm11 q11 qm1m1 q20 qm20 q02 q0m2
