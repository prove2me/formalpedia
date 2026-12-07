-- Prove2me | Definitions.hex_0d.hex_c8.Def_QTimeLock_Grover
-- name    : QTimeLock_Grover
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:00.225323+00:00
-- url     : https://prove2.me/theorems/0dc8df1b-7410-5bcd-8346-fef2f90240d4
-- title:
--   Exact Grover search: $|\mathrm{Init}\rangle$, $R_{\mathrm{Init}}$, $R_s$, $|\mathrm{Bad}\rangle$ and search algorithms
-- statement:
--   **Section 2.4 (exact Grover search).** On the space with orthonormal basis $\{|\bot\rangle\}\cup\{|x\rangle:x\in\iota\}$, $N=|\iota|$:
--   $$|\mathrm{Init}\rangle:=\sqrt{1-N\sin^2\theta}\,|\bot\rangle+\sin\theta\sum_{x\in\iota}|x\rangle,\qquad R_{\mathrm{Init}}:=2|\mathrm{Init}\rangle\langle\mathrm{Init}|-I,$$
--   $$R_s:=I-2|s\rangle\langle s|,\qquad |\mathrm{Bad}\rangle:=\frac{|\mathrm{Init}\rangle-\sin\theta|s\rangle}{\cos\theta}.$$
--   With $\iota=[N]$ these are the objects of the proof of Lemma 2.7; with $\iota=\{0,1\}^k$ the state is Equation (4) of the solver.
--
--   A **search algorithm with $Q$ queries** on this space (with an arbitrary finite workspace) starts from a fixed unit vector, applies $Q$ times the query $R_s\otimes I$ followed by a fixed unitary, and ends with a POVM with outcomes in $[N]$; it depends on $s$ only through the oracle.
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, pp. 10–12, Section 2.4, proof of Lemma 2.7, Equation (4)

import Mathlib
import Definitions.hex_fc.hex_83.Def_QTimeLock_Basic

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QTimeLock

/-! # Exact Grover search (Section 2.4, pp. 10–11)

The search space has orthonormal basis `{|⊥⟩} ∪ {|x⟩ : x ∈ ι}` (`Option ι`, `none = ⊥`), with
`N = |ι|` elements (`ι = [N]` in Section 2.4, `ι = {0,1}^k` in Equation (4)). -/

/-- `|Init⟩ := √(1 − N sin²θ)|⊥⟩ + sin θ ∑_{x∈ι}|x⟩`, `N = |ι|` (proof of Lemma 2.7, p. 10;
Equation (4), p. 12). -/
def initState (ι : Type) [Fintype ι] (θ : ℝ) : Option ι → ℂ
  | none => (Real.sqrt (1 - (Fintype.card ι : ℝ) * Real.sin θ ^ 2) : ℂ)
  | some _ => (Real.sin θ : ℂ)

/-- The reflection `2|v⟩⟨v| − I` about a vector `v` (`R_Init` for `v = |Init⟩`). -/
def reflAbout {κ : Type} [Fintype κ] [DecidableEq κ] (v : κ → ℂ) : Matrix κ κ ℂ :=
  (2 : ℂ) • outer v v - 1

/-- The reflection `R_s := I − 2|s⟩⟨s|` about the marked element `s` (p. 10). -/
def markRefl {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) : Matrix κ κ ℂ :=
  1 - (2 : ℂ) • outer (ket s) (ket s)

/-- `|Bad⟩ := (|Init⟩ − sin θ|s⟩)/cos θ` (proof of Lemma 2.7, p. 10). -/
def badVec (ι : Type) [Fintype ι] [DecidableEq ι] (θ : ℝ) (s : ι) : Option ι → ℂ :=
  ((Real.cos θ : ℂ)⁻¹) • (initState ι θ - (Real.sin θ : ℂ) • ket (some s))

/-- A search algorithm on `{|⊥⟩, |1⟩, …, |N⟩}` (with an arbitrary finite workspace `Fin e`) making
`Q` queries to the oracle `R_s` (Lemma 2.7, p. 10): a fixed initial unit vector, then `Q` times the
query `R_s ⊗ I` followed by a fixed unitary, then a POVM with outcomes in `[N]`. Nothing in the
algorithm depends on `s` except through the oracle. -/
structure SearchAlg (N Q : ℕ) where
  e : ℕ
  init : Option (Fin N) × Fin e → ℂ
  U : Fin Q → Matrix (Option (Fin N) × Fin e) (Option (Fin N) × Fin e) ℂ
  M : Fin N → Matrix (Option (Fin N) × Fin e) (Option (Fin N) × Fin e) ℂ
  unit_init : IsUnitVec init
  unitary : ∀ t, IsUnitary (U t)
  povm : IsPOVM M

namespace SearchAlg

variable {N Q : ℕ}

/-- The final state of the algorithm with marked element `s`. -/
def final (A : SearchAlg N Q) (s : Fin N) : Option (Fin N) × Fin A.e → ℂ :=
  (List.finRange Q).foldl
    (fun v t => A.U t *ᵥ ((markRefl (some s) ⊗ₖ (1 : Matrix (Fin A.e) (Fin A.e) ℂ)) *ᵥ v)) A.init

/-- The probability that the algorithm outputs `s` when `s` is the marked element. -/
def succProb (A : SearchAlg N Q) (s : Fin N) : ℝ :=
  (braket (A.final s) (A.M s *ᵥ A.final s)).re

end SearchAlg

end QTimeLock


