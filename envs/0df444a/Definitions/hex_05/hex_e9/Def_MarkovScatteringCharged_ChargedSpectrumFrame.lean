-- Prove2me | Definitions.hex_05.hex_e9.Def_MarkovScatteringCharged_ChargedSpectrumFrame
-- name    : MarkovScatteringCharged_ChargedSpectrumFrame
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:17.234147+00:00
-- url     : https://prove2.me/theorems/05e9a993-2a66-4d77-8656-ac5b25ae46f7
-- title:
--   Shared-site coefficient context · ChargedSpectrumFrame
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ChargedSpectrumFrame.lean

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A spectral coordinate frame for a transition matrix on a finite set. -/
namespace MarkovScattering.ChargedSpectrum.Sites
open Matrix
variable {A : Type*} [Fintype A] [DecidableEq A]

structure Frame (P : Matrix A A ℂ) where
  synth : Matrix A A ℂ
  analyze : Matrix A A ℂ
  gain : A → ℝ
  synth_analyze : synth * analyze = 1
  analyze_synth : analyze * synth = 1
  kernel_eq : P = synth * Matrix.diagonal (fun a => (gain a : ℂ)) * analyze

end MarkovScattering.ChargedSpectrum.Sites


