-- Prove2me | Definitions.hex_cb.hex_b2.Def_QuantumXYSampling
-- name    : QuantumXYSampling
-- status  : Definition
-- author  : @alingalatan
-- created : 2026-12-18T19:37:48.41782+00:00
-- url     : https://prove2.me/theorems/cbb2ad4d-ce2e-58f1-a0e3-4dc25369872f
-- title:
--   Dyadic words, requested counts and approximate prefix boundaries
-- statement:
--   Let $m$ be the cardinality of a finite nonempty alphabet and let $K$ be a positive integer. Put $d=1+\lfloor\log_2(4Km)\rfloor$ and $N=2^d$. A word of length $d$ is an integer from $0$ to $N-1$. Its fair law is counting measure divided by $N$.
--
--   For a measure $\mu$ write $p_a=\mu.\mathrm{real}(\{a\})$ for the real-valued singleton mass. A cover assigns natural numbers $u_a$ with $Np_a\le u_a\le Np_a+2$. The request at $a$ is $\lceil (1-1/K)u_a\rceil$. For a rational prefix estimate $f_j$ the boundary after $j$ cells is
--   $$
--   B_j=4j+\lfloor(N-4m)f_j\rfloor_{\mathbb N}.
--   $$
--   The natural-number floor truncates negative inputs at zero. The four reserved words per cell absorb both approximation and rounding errors. See [Galatan, v2, §8](https://doi.org/10.5281/zenodo.25395811).
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/PrefixTable.lean#L1-L63

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Fair-bit samples and minimum cell counts, with implicit interval boundaries.
Alin Galatan, Beyond 5/7 for quantum XY, v2, Section 8.4.
Adapted from Tickets.lean and PrefixTable.lean, revision 2decf4493.
SPDX-License-Identifier: Apache-2.0 -/
noncomputable section
namespace QuantumXY.Sampling
open MeasureTheory
open scoped ENNReal

abbrev Word (k : ℕ) := Fin (2^k)

def fair (k : ℕ) : Measure (Word k) :=
  (((2^k : ℕ) : ℝ≥0∞))⁻¹ • Measure.count

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

def bits (α : Type*) [Fintype α] (K : ℕ) := Nat.log 2 (4 * K * Fintype.card α) + 1

def request (K : ℕ) (u : α → ℕ) (a : α) := ⌈(1-1/(K:ℝ)) * u a⌉₊

def Covers (μ : Measure α) (K : ℕ) (u : α → ℕ) : Prop :=
  ∀ a, (2:ℝ)^bits α K * μ.real {a} ≤ u a ∧
    (u a:ℝ) ≤ (2:ℝ)^bits α K * μ.real {a} + 2


/-- Boundary after the first `j` of `m` cells. The four reserved words per
cell pay for the two prefix errors, rounding, and the ticket overestimate. -/
def prefixBoundary (N m : ℕ) (f : ℕ → ℚ) (j : ℕ) : ℕ :=
  4 * j + ⌊((N - 4*m : ℕ) : ℚ) * f j⌋₊

end QuantumXY.Sampling
end


