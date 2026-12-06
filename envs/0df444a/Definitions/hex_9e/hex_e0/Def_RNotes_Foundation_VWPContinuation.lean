-- Prove2me | Definitions.hex_9e.hex_e0.Def_RNotes_Foundation_VWPContinuation
-- name    : RNotes_Foundation_VWPContinuation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:27:15.678055+00:00
-- url     : https://prove2.me/theorems/9ee03a76-bcde-50cb-aff7-7cf981a43ae2
-- title:
--   Lost Notebook formalization support module Foundation.VWPContinuation
-- statement:
--   Support module `RNotes.Foundation.VWPContinuation` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.VWPContinuation of the rnote repository at 163a232e.

import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Polynomial very-well-poised continuation

The quotient `(1-a*Q^(2*k))/(1-a) * (a;Q)_k` has a polynomial continuation
at `a=1`. This leaf records that continuation without importing Watson's
transformation or infinite-product theory.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_6.Watson

open RNotes

/-- Polynomial continuation of
`(1-a*Q^(2*k))/(1-a) * (a;Q)_k` at `a=1`. -/
noncomputable def vwpContinuation (a Q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      (1 - a * Q ^ (2 * (n + 1))) *
        Upstream.finiteQPoch (a * Q) Q n

private theorem continuous_finiteQPoch_parameter_mul
    (Q : ℂ) (n : ℕ) :
    Continuous (fun a : ℂ => Upstream.finiteQPoch (a * Q) Q n) := by
  induction n with
  | zero =>
      simpa [Upstream.finiteQPoch_zero] using
        (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | succ n ih =>
      rw [show
        (fun a : ℂ => Upstream.finiteQPoch (a * Q) Q (n + 1)) =
          fun a : ℂ => Upstream.finiteQPoch (a * Q) Q n *
            (1 - (a * Q) * Q ^ n) by
              funext a
              rw [Upstream.finiteQPoch_succ]]
      exact ih.mul (by fun_prop)

@[fun_prop] theorem continuous_vwpContinuation
    (Q : ℂ) (k : ℕ) :
    Continuous (fun a : ℂ => vwpContinuation a Q k) := by
  cases k with
  | zero => simpa [vwpContinuation] using
      (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | succ n =>
      simp only [vwpContinuation]
      have hfactor :
          Continuous (fun a : ℂ => 1 - a * Q ^ (2 * (n + 1))) := by
        fun_prop
      exact hfactor.mul (continuous_finiteQPoch_parameter_mul Q n)

end RNotes.PartII.Chapter03.Entry_3_6_6.Watson


