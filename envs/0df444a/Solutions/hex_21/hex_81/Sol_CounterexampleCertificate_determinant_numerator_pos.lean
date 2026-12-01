-- Prove2me | solution 1 for CounterexampleCertificate.determinant_numerator_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:44.417165+00:00
-- url     : https://prove2.me/submissions/717f87d7-143c-4949-8f1a-78b7b5cd15e0

module
public import Mathlib
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate

set_option autoImplicit true
@[expose] public section
public section
open CounterexampleCertificate
namespace CounterexampleCertificate
theorem _root_.solution (s : ℝ) (hs : 3 ≤ s) :
    0 < 228 * s ^ 2 - 12 * s - 3 := by
  have h₁ : 0 ≤ 228 * (s - 3) ^ 2 := by positivity
  have h₂ : 0 ≤ 1356 * (s - 3) := by
    have : 0 ≤ s - 3 := by linarith
    positivity
  nlinarith
end CounterexampleCertificate
