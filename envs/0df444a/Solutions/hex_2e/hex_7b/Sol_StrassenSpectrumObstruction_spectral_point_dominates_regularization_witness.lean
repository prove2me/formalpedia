-- Prove2me | solution 1 for StrassenSpectrumObstruction.spectral_point_dominates_regularization_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:43:23.320609+00:00
-- url     : https://prove2.me/submissions/8127eb36-6892-4ddf-9382-335bdbb3ecfe

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_f8.hex_85.Thm_StrassenSpectrumObstruction_intSpectralPoint_pow

open StrassenSpectrumObstruction

theorem solution {S : Type} (R : StrassenSemiring S)
    (A : S → Prop) (w : S → Int) (φ : IntSpectralPoint R)
    (hdom : ∀ a, A a → w a ≤ φ.eval a)
    (s a : S) (n : Nat) (ha : A a) (hle : R.le a (semiringPow R s n)) :
    w a ≤ (φ.eval s) ^ n := by
  have h1 : w a ≤ φ.eval a := hdom a ha
  have h2 : φ.eval a ≤ φ.eval (semiringPow R s n) := φ.eval_mono a _ hle
  rw [intSpectralPoint_pow φ s n] at h2
  exact Int.le_trans h1 h2
