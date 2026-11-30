-- Prove2me | solution 1 for FullFormalization.D_pos
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-09T05:50:29.712982+00:00
-- url     : https://prove2.me/submissions/f072554d-9584-4823-8468-cc7e2b094f3e

-- Generated from F:/20261008/FullFormalization\FullFormalization\Coefficients.lean (Phase 3-4): proof kept, declaration hoisted out
-- of its namespace as the top-level `theorem solution`, shorter
-- helpers pasted verbatim, imports rewritten to Def bundles and
-- Thm_ stubs.
/-
  FullFormalization.Coefficients

  Source: `auditable_full_proof_nag_and_five_algorithm_cn.md`, sections 4 and 5.

  All scalar coefficient sequences of the rational-momentum Nesterov
  certificate, transcribed verbatim from the source:

    (4.1)  d_j = j (j+7) / 8
    (4.2)  tau = 1/(2 (2 d_N + 1)) = 2 / (N^2 + 7 N + 4)
    (4.3)  h_j = (j+2)/2 - j(j+1)(j+2) / (2 (N+1)(N+2))
    (4.4)  H_j = (j+1)(j+4)/4 - j(j+1)(j+2)(j+3) / (8 (N+1)(N+2))
    (4.7)  D_0 = 2 d_N + 1
    (4.8)  D_j = 2 d_N - d_{j-1}          (1 <= j <= N)
    (4.11) a_j = H_j / D_{j+1}            (0 <= j < N)
    (4.12) a_{-1} = 0,  a_N = 1
    (4.13) b_j = a_j - a_{j-1}            (0 <= j <= N)
    (3.2)  m_k = k / (k+3)

  Representation choices (recorded in DEPENDENCY_MAP.md, section 9, and in
  THEOREM_AUDIT.md):

  * Coefficients are real-valued.  Every division below is a division in the
    exact characteristic-zero field `R`; no floating point arithmetic and no
    finite enumeration is used anywhere.  All identities in
    `CoefficientIdentities.lean` are proved symbolically in `N` and `j`.

  * `D` is defined by the source's two-case definition: index `0` uses the
    separately-declared `D_0`, and the source explicitly warns (line 427) that
    formula (4.8) must not be extended mechanically to `j = 0`.  The Lean
    definition reproduces exactly that two-case split.

  * `a` uses the source's separate endpoint values: `a_N = 1` is *not* equal to
    `H_N / D_{N+1}`, so it is a genuine case split, not a convenience.

  * `a_{-1} = 0` is not an index of `a : Nat -> R`; it is absorbed into the
    definition of `b`, where `b_0 := a_0 - a_{-1} = a_0`.
-/

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Theorems.hex_01.hex_95.Thm_FullFormalization_D_succ
import Theorems.hex_13.hex_78.Thm_FullFormalization_D_zero_capital
import Theorems.hex_48.hex_37.Thm_FullFormalization_d_mono
import Theorems.hex_d0.hex_a9.Thm_FullFormalization_d_one

namespace FullFormalization

















/-! ## Basic closed forms used throughout

These are the elementary evaluations that every later module relies on.
They are consequences of the definitions, not extra assumptions. -/

























/-! ## `tau` vs `1 / (2 (2 d_N + 1))`  (source (4.2)) -/













end FullFormalization

open FullFormalization


open FullFormalization in

theorem solution (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ N + 1) : 0 < D N j := by
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    rw [D_zero_capital]
    have hNpos : 0 < d N := by
      have h := d_mono (show 1 ≤ N from hN)
      rw [d_one] at h
      linarith
    linarith
  · rw [D_succ N j hjpos]
    have hjd : j - 1 ≤ N := by omega
    have hmono : d (j - 1) ≤ d N := d_mono hjd
    have hNpos : 0 < d N := by
      have h := d_mono (show 1 ≤ N from hN)
      rw [d_one] at h
      linarith
    linarith
