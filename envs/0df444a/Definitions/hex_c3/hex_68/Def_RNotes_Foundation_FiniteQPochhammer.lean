-- Prove2me | Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
-- name    : RNotes_Foundation_FiniteQPochhammer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:57:00.925719+00:00
-- url     : https://prove2.me/theorems/c368950a-fdda-55ac-8745-ea1a452d412a
-- title:
--   Lost Notebook formalization support module Foundation.FiniteQPochhammer
-- statement:
--   Support module `RNotes.Foundation.FiniteQPochhammer` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.FiniteQPochhammer of the rnote repository at 163a232e.

import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite q-Pochhammer algebra

These identities use only the recursive finite q-Pochhammer symbol. Keeping
them below the analytic product layer lets finite certificates depend on
algebra alone.
-/

namespace RNotes

/-- The recursive finite q-Pochhammer symbol is its range product. -/
theorem finiteQPoch_eq_prod_range {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    Upstream.finiteQPoch a q n =
      ∏ k ∈ Finset.range n, (1 - a * q ^ k) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, ih, Finset.prod_range_succ]

/-- Shifting the parameter removes the initial factor without division. -/
theorem finiteQPoch_parameter_shift {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    (1 - a) * Upstream.finiteQPoch (a * q) q n =
      (1 - a * q ^ n) * Upstream.finiteQPoch a q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      rw [show a * q * q ^ n = a * q ^ (n + 1) by rw [pow_succ']; ring]
      calc
        (1 - a) *
              (Upstream.finiteQPoch (a * q) q n *
                (1 - a * q ^ (n + 1))) =
            ((1 - a) * Upstream.finiteQPoch (a * q) q n) *
              (1 - a * q ^ (n + 1)) := by ring
        _ = ((1 - a * q ^ n) * Upstream.finiteQPoch a q n) *
              (1 - a * q ^ (n + 1)) := by rw [ih]
        _ = (1 - a * q ^ (n + 1)) *
              (Upstream.finiteQPoch a q n * (1 - a * q ^ n)) := by ring

/-- Finite q-Pochhammer products split at an arbitrary prefix. -/
theorem finiteQPoch_add {R : Type*} [CommRing R]
    (a q : R) (m n : ℕ) :
    Upstream.finiteQPoch a q (m + n) =
      Upstream.finiteQPoch a q m *
        Upstream.finiteQPoch (a * q ^ m) q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.add_succ, Upstream.finiteQPoch_succ, ih,
        Upstream.finiteQPoch_succ, pow_add]
      ring

/-- Exposing the initial factor shifts the parameter without division. -/
theorem finiteQPoch_succ_head {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    Upstream.finiteQPoch a q (n + 1) =
      (1 - a) * Upstream.finiteQPoch (a * q) q n := by
  rw [show n + 1 = 1 + n by omega, finiteQPoch_add]
  rw [Upstream.finiteQPoch_succ]
  simp

/-- Two successive factors exposed at once. -/
theorem finiteQPoch_add_two {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    Upstream.finiteQPoch a q (n + 2) =
      Upstream.finiteQPoch a q n *
        (1 - a * q ^ n) * (1 - a * q ^ (n + 1)) := by
  rw [show n + 2 = (n + 1) + 1 by omega,
    Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]

/-- A base-q product of even length splits into its even and odd factors. -/
theorem finiteQPoch_even_odd {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    Upstream.finiteQPoch a q (2 * n) =
      Upstream.finiteQPoch a (q ^ 2) n *
        Upstream.finiteQPoch (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega,
        finiteQPoch_add_two, ih,
        Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      simp only [mul_pow, pow_two]
      ring

end RNotes


