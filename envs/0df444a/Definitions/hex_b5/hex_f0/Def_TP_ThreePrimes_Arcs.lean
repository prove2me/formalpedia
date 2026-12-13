-- Prove2me | Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs
-- name    : TP_ThreePrimes_Arcs
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:14:28.487887+00:00
-- url     : https://prove2.me/theorems/b5f08c38-34ee-5efe-8661-81c4c158581c
-- title:
--   Major and minor arcs on a discrete circle
-- statement:
--   Let $\mathcal I_P = \{(q, a) : 1 \le q \le P,\ 0 \le a < q,\ (a, q) = 1\}$ (`arcIdx`). For $M, N, L$, the major arc around $a/q$ is $\mathfrak M(q, a) = \{0 \le j < M : \|j/M - a/q\| \le L/N\}$ (`arc`), and the minor arcs $\mathfrak m$ are the $j < M$ in no major arc (`minor`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Arcs.lean

import Mathlib
import Definitions.hex_68.hex_6b.Def_TP_ThreePrimes_CircleShift
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical

namespace ThreePrimes

/-- Index set of the major arcs: `1 ≤ q ≤ P`, `0 ≤ a < q`, `(a, q) = 1`. -/
def arcIdx (P : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 P).sigma fun q ↦ (range q).filter fun a ↦ Nat.Coprime a q

/-- The major arc around `a/q`, as a set of `j < M`. -/
noncomputable def arc (M N L : ℕ) (x : Σ _ : ℕ, ℕ) : Finset ℕ :=
  (range M).filter fun j ↦ distInt ((j : ℝ) / M - (x.2 : ℝ) / x.1) ≤ (L : ℝ) / N

/-- The minor arcs. -/
noncomputable def minor (M N L P : ℕ) : Finset ℕ :=
  (range M).filter fun j ↦ ∀ x ∈ arcIdx P, j ∉ arc M N L x

end ThreePrimes


