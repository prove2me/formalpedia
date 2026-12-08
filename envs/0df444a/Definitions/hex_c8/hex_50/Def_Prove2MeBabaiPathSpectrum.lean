-- Prove2me | Definitions.hex_c8.hex_50.Def_Prove2MeBabaiPathSpectrum
-- name    : Prove2MeBabaiPathSpectrum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:59:49.424833+00:00
-- url     : https://prove2.me/theorems/c8508bca-30b1-54e8-afcf-e3109458b0eb
-- title:
--   The entire Babai spectrum of an n-vertex path — definitions
-- statement:
--   The graph joins distinct positions whose original path distance belongs to the chosen set. The spectrum uses all sets of k positive distances less than n.
-- source:
--   Johnson, Kaya and Matzke, Babai numbers and Babai spectra of paths and cycles, Conjecture 2.1, https://arxiv.org/abs/2409.04869

import Mathlib

namespace Prove2MeBabaiPathSpectrum

def distanceGraph (n : ℕ) (D : Finset ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ Nat.dist i.val j.val ∈ D
  symm.symm := by
    intro i j h
    exact ⟨h.1.symm, by simpa [Nat.dist_comm] using h.2⟩
  loopless.irrefl := by simp

def spectrum (n k : ℕ) : Set ℕ :=
  {r | ∃ D : Finset ℕ, D ⊆ Finset.Ico 1 n ∧ D.card = k ∧
    (distanceGraph n D).chromaticNumber = (r : ℕ∞)}

end Prove2MeBabaiPathSpectrum


