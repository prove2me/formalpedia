-- Prove2me | Definitions.hex_30.hex_db.Def_B66S0304
-- name    : B66S0304
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:39:20.64856+00:00
-- url     : https://prove2.me/theorems/30db1ae8-d3e8-5b63-b9a0-7b8c9164716c
-- title:
--   Countable feasible integer laws and the adjacent-root envelope
-- statement:
--   Nonnegative masses sum to one, have mean μ, and have a finite second moment at most v. Feasible tail values are defined by convergent sums, without imposing a support cutoff.
-- source:
--   Formalized research result, inventory entry S03-04.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace S0304

/-- All probability laws on ℕ with the specified mean and an upper bound on the second moment; no finite-support restriction. -/
def feasible (μ v : ℝ) (t : ℕ) (a : ℝ) := ∃ (p : ℕ → ℝ) (s : ℝ), (∀ n, 0≤p n) ∧
  HasSum p 1 ∧ HasSum (fun n : ℕ => (n:ℝ)*p n) μ ∧ HasSum (fun n : ℕ => (n:ℝ)^2*p n) s ∧ s≤v ∧
  HasSum (fun n => (if t≤n then (1:ℝ) else 0)*p n) a

/-- Three-point extremizer weights at j, j+1, and t, for a specified tail mass r. -/
def lowWeightAtT (μ v : ℝ) (j t : ℕ) : ℝ :=
  (v - (2 * (j : ℝ) + 1) * μ + (j : ℝ) * ((j : ℝ) + 1)) /
    (((t : ℝ) - j) * ((t : ℝ) - j - 1))

def lowWeightAtSucc (μ r : ℝ) (j t : ℕ) : ℝ := μ - (j : ℝ) - ((t : ℝ) - j) * r

def lowWeightAtJ (μ r : ℝ) (j t : ℕ) : ℝ :=
  (j : ℝ) + 1 - μ + ((t : ℝ) - j - 1) * r

def index (μ v : ℝ) (t : ℕ) := min (t-2) ⌊((t:ℝ)*μ-v)/(t-μ)⌋₊
def envelope (μ v : ℝ) (t : ℕ) := if v≤(t:ℝ)*μ then lowWeightAtT μ v (index μ v t) t else μ/t

end S0304


