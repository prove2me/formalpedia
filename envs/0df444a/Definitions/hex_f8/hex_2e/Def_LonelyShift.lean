-- Prove2me | Definitions.hex_f8.hex_2e.Def_LonelyShift
-- name    : LonelyShift
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:27:48.869211+00:00
-- url     : https://prove2.me/theorems/f82e4612-868c-5529-baa4-35f235decbee
-- title:
--   Lonely times for integer speeds, signed residue classes, and a 15-speed example
-- statement:
--   `LonelyShift.Lonely k S`: for a finite set $S$ of positive integer relative speeds, some $t > 0$ has $|vt - z| \ge 1/k$ for every $v \in S$ and every integer $z$ (the Lonely Runner property with $k$ runners counting the stationary one). `LonelyShift.cls q v` $= \min(v \bmod q,\ q - v \bmod q)$, the signed residue class $\{b, -b\}$ of $v$ mod $q$. `LonelyShift.exampleSpeeds` is the set $\{10, 48, 51, 58, 59, 92, 98, 171, 178, 195, 198, 199, 219, 224, 304\}$.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *Moving off a rational grid* (2026). These are conditional criteria for the integer-speed Lonely Runner problem: they say what a counterexample must look like at a prime modulus $q$ with $k < q \le 2k$ ($k$ runners counting the stationary one). They do not prove a new case of the conjecture, which is known up to 13 runners (Rosenfeld 2025; Trakulthongchai 2025; Sungkawichai and Trakulthongchai 2026). For related modular methods see J. Barajas and O. Serra, *The Lonely Runner with Seven Runners* (2008). Priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), Moving off a rational grid: a perturbation criterion for the Lonely Runner problem, 2026

import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace LonelyShift

/-- A common positive time at distance at least 1/k from every integer. -/
def Lonely (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ v ∈ S, ∀ z : ℤ, 1 / (k : ℝ) ≤ |(v : ℝ)*t - z|

/-- The two opposite nonzero residues are counted as a single class. -/
def cls (q v : ℕ) := min (v%q) (q-v%q)

/-- The nearby-grid search is incomplete even with all pivots. -/
def exampleSpeeds : Finset ℕ :=
  {10,48,51,58,59,92,98,171,178,195,198,199,219,224,304}

end LonelyShift


