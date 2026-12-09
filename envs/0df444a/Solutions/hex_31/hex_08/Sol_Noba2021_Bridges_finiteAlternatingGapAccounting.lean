-- Prove2me | solution 1 for Noba2021.Bridges.finiteAlternatingGapAccounting
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:29:29.788789+00:00
-- url     : https://prove2.me/submissions/ed625442-ed0d-4598-91d8-48f1b4b71e51

import Theorems.hex_17.hex_97.Thm_Noba2021_Bridges_clippedGapSaturation
import Mathlib
open Set
set_option autoImplicit false

theorem solution (ε : ℝ) (hε : 0 ≤ ε) (u d : ℕ → ℝ)
    (hu : ∀ i, ε ≤ u i) (hd : ∀ i, ε ≤ d i)
    (g L R : ℕ → ℝ) (hg₀ : g 0 = 0) (hL₀ : L 0 = 0) (hR₀ : R 0 = 0)
    (hstep : ∀ i,
      let a := max 0 (u i)-max 0 (u i-(ε-g i))
      let b := max 0 (d i)-max 0 (d i-(g i+a))
      g (i+1) = g i+a-b ∧ L (i+1) = L i+a ∧ R (i+1) = R i+b) :
    ∀ i, g i = 0 ∧ L i = i*ε ∧ R i = i*ε := by
  intro i
  induction i with
  | zero => simpa only [Nat.cast_zero,zero_mul] using And.intro hg₀ (And.intro hL₀ hR₀)
  | succ i ih =>
    obtain ⟨hg,hL,hR⟩ := ih
    obtain ⟨hg',hL',hR'⟩ := hstep i
    have h := Noba2021.Bridges.clippedGapSaturation (u i) ε hε
    have H := h.2.2.1 (hu i)
    have h' := Noba2021.Bridges.clippedGapSaturation (d i) ε hε
    have H' := h'.2.2.1 (hd i)
    simp only [hg,sub_zero,zero_add,H,H',sub_self,hL,hR,Nat.cast_succ] at hg' hL' hR' ⊢
    exact ⟨hg',by rw [hL']; ring,by rw [hR']; ring⟩
