-- Prove2me | solution 1 for SumsDifferences.admissible_le_of_rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:28.164549+00:00
-- url     : https://prove2.me/submissions/00acabfb-428f-45c3-9b60-04e05db25ed8

module
public import Mathlib
public import Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
namespace SumsDifferences
theorem _root_.solution {θ r C : ℝ} (hC : 0 < C)
    (hbound : ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → (#(A + B) : ℝ) ≤ 2 * #A →
      (#(A - B) : ℝ) ≤ C * (#(A + B) : ℝ) ^ r)
    (h : Admissible θ) : θ ≤ r := by
  obtain ⟨-, hfam⟩ := h
  obtain ⟨c, hc, hAB⟩ := hfam 2 one_lt_two
  by_contra hlt
  push_neg at hlt
  set δ : ℝ := θ - r with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set M : ℝ := C / c with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  set N : ℕ := ⌈M ^ (1 / δ)⌉₊ + 1 with hNdef
  obtain ⟨A, B, hcard, hBne, hsmall, hlow⟩ := hAB (max N 1)
  have hAne : A.Nonempty := by
    rw [← card_pos]
    have : 1 ≤ #A := le_trans (le_max_right N 1) hcard
    omega
  have hs : (0 : ℝ) < #(A + B) := by exact_mod_cast (hAne.add hBne).card_pos
  have hsN : (N : ℝ) ≤ (#(A + B) : ℝ) := by
    have h1 : #A ≤ #(A + B) := card_le_card_add_right hBne
    have h2 : N ≤ #A := le_trans (le_max_left N 1) hcard
    exact_mod_cast le_trans h2 h1
  have hbig : M ^ (1 / δ) < (#(A + B) : ℝ) := by
    have h1 := Nat.le_ceil (M ^ (1 / δ))
    have hN : (N : ℝ) = (⌈M ^ (1 / δ)⌉₊ : ℝ) + 1 := by rw [hNdef]; push_cast; ring
    rw [hN] at hsN
    linarith
  have hupper := hbound A B hAne hBne hsmall
  have hsplit : (#(A + B) : ℝ) ^ θ = (#(A + B) : ℝ) ^ δ * (#(A + B) : ℝ) ^ r := by
    rw [← Real.rpow_add hs, hδdef]; ring_nf
  have hrpos : (0 : ℝ) < (#(A + B) : ℝ) ^ r := Real.rpow_pos_of_pos hs r
  have hcontr : c * (#(A + B) : ℝ) ^ δ ≤ C := by
    have hchain : c * (#(A + B) : ℝ) ^ θ ≤ C * (#(A + B) : ℝ) ^ r := le_trans hlow hupper
    rw [hsplit] at hchain
    have : (c * (#(A + B) : ℝ) ^ δ) * (#(A + B) : ℝ) ^ r ≤ C * (#(A + B) : ℝ) ^ r := by
      nlinarith
    exact le_of_mul_le_mul_right this hrpos
  have hgt : M < (#(A + B) : ℝ) ^ δ := by
    have h2 : (M ^ (1 / δ)) ^ δ < ((#(A + B) : ℝ)) ^ δ :=
      Real.rpow_lt_rpow (by positivity) hbig hδ
    rwa [← Real.rpow_mul hMpos.le, one_div, inv_mul_cancel₀ (ne_of_gt hδ), Real.rpow_one] at h2
  rw [hMdef, div_lt_iff₀ hc] at hgt
  nlinarith
end SumsDifferences
