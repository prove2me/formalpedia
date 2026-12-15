-- Prove2me | solution 1 for GMProbEnc.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:41:04.037805+00:00
-- url     : https://prove2.me/submissions/ce4e2638-2892-4a05-878e-a7766c345ab0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR
import Theorems.hex_c2.hex_75.Thm_GMProbEnc_corollary_2

set_option autoImplicit false

open Polynomial

theorem solution (hQRA : GMProbEnc.QRA) (P₁ P₂ : ℕ[X]) (hP₁ : GMProbEnc.PosPoly P₁)
    (hP₂ : GMProbEnc.PosPoly P₂)
    (E : ℕ → Finset ℕ) (hE : ∀ k, E k ⊆ GMProbEnc.H k)
    (hEfrac : ∀ k, (GMProbEnc.H k).card ≤ P₁.eval k * (E k).card)
    (S : ℕ → Finset ℕ) (hS : ∀ k, ∀ n ∈ E k, S n ⊆ GMProbEnc.NonRes n)
    (hSfrac : ∀ k, ∀ n ∈ E k, (GMProbEnc.NonRes n).card ≤ P₂.eval k * (S n).card)
    (Q : ℕ[X]) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ C : GMProbEnc.Circuit (2 * k + 2 * k + 2 * k) 1,
      (∀ n ∈ E k, ∀ s ∈ S n, ∀ x ∈ GMProbEnc.Zone n,
          C.bit (GMProbEnc.qrInput3 k n s x) = GMProbEnc.Qn n x) →
        Q.eval k < C.size := by
  have hP₃ : GMProbEnc.PosPoly (2 : ℕ[X]) := by
    intro k
    simp
  obtain ⟨K, hK⟩ := GMProbEnc.corollary_2 hQRA P₁ P₂ (2 : ℕ[X]) hP₁ hP₂ hP₃ E hE hEfrac S hS hSfrac Q
  refine ⟨K, ?_⟩
  intro k hk C hC
  refine hK k hk C ?_
  intro n hn s hs
  unfold GMProbEnc.Approximates
  have hfilter : (GMProbEnc.Zone n).filter
      (fun x => C.bit (GMProbEnc.qrInput3 k n s x) = GMProbEnc.Qn n x) = GMProbEnc.Zone n := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    exact hC n hn s hs x hx
  rw [hfilter]
  have hrecip : GMProbEnc.recip (2 : ℕ[X]) k = 1 / 2 := by
    simp [GMProbEnc.recip]
  rw [hrecip]
  norm_num
