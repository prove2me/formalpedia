-- Prove2me | Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection
-- name    : MittenQLDPC_MagicInjection
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:19.83748+00:00
-- url     : https://prove2.me/theorems/6007eb09-bee4-5353-8cff-fcf2fbe875af
-- title:
--   Repetition code over $\mathbb F_2[G]$, magic port, merged codes $\mathrm{Merge}_I$, $\mathrm{Merge}_{II}$ and their component qubits
-- statement:
--   `repMat d` $=\mathrm{Rep}(d)\in\mathcal R^{(d-1)\times d}$ with $e$ at $(i,i)$, $(i,i+1)$. Surface-code stack $\mathrm{LP}(\mathrm{Rep}(d),\mathrm{Rep}(d))$, magic port $\mathrm{LP}(\mathrm{Rep}(d),B)$. `etaRow d` $=\eta\in\mathcal R^{1\times(d+2)}$ with $e$ in the first column of $\mathrm{Rep}(d)$ and in the first column ($a_0$, resp. $b_0$) of the $1\times2$ factor (the marked information bits of Figure 6), $0$ elsewhere; `mergeFactor d M` $=[\mathrm{Rep}(d)\oplus M;\eta]$. $\mathrm{Merge}_I=\mathrm{LP}(\mathrm{Rep}(d),[\mathrm{Rep}(d)\oplus B;\eta_I])$ and $\mathrm{Merge}_{II}=\mathrm{LP}([\mathrm{Rep}(d)\oplus A;\eta_{II}],B)$. `IsProcessorQubitII`: the qubits of $\mathrm{LP}(A,B)$ inside $\mathrm{Merge}_{II}$ (first-block rows of $A$'s columns, second-block row of $A$); `IsPortQubitI`: the qubits of the magic port inside $\mathrm{Merge}_I$ (first-block columns of $B$, second-block column of $B$'s row).
-- source:
--   arXiv:2607.28795v2, Example 1, p. 22; Appendix E, pp. 49-53; Figure 6, p. 50

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix

noncomputable section

/-!
# Repetition code over `F₂[G]`, magic port and the merged codes of parallel magic-state injection

Bhardwaj et al., arXiv:2607.28795v2, Example 1 (p. 22), Appendix E (pp. 49-56), Figure 6 (p. 50),
Appendix E.2 (p. 53).

* `repMat d = Rep(d)`: the `(d−1) × d` repetition-code check matrix with ones at `(i, i)` and
  `(i, i+1)`, viewed over `F₂[G]` by replacing each `1` with the identity `e` (p. 49).
  The surface-code stack is `LP(Rep(d), Rep(d))`, the magic port `LP(Rep(d), B)`.
* `etaRow d ∈ R^{1×(d+2)}` (columns `Fin d ⊕ Fin 2`): the entry `e` in the column of the marked
  information bit of `Rep(d)` (its first column) and in the column of the marked information bit of
  the `1 × 2` factor (its first column, `a₀` resp. `b₀`, the free column carrying the canonical
  logicals), `0` elsewhere.
* `mergeFactor d M = [Rep(d) ⊕ M ; η] ∈ R^{(d+1)×(d+2)}` for `M ∈ R^{1×2}` (`⊕` block diagonal),
  rows `(Fin (d−1) ⊕ Fin 1) ⊕ Fin 1` (`Rep(d)` rows, the row of `M`, the row `η`), columns
  `Fin d ⊕ Fin 2`.
* `Merge_I = LP(Rep(d), mergeFactor d B)` and `Merge_II = LP(mergeFactor d A, B)`.
* `IsProcessorQubitII q`: `q` is a qubit of the processor code `LP(A, B)` inside `Merge_II` —
  first block rows `inr _` (the columns of `A`), second block row `inl (inr 0)` (the row of `A`).
* `IsPortQubitI q`: `q` is a qubit of the magic port `LP(Rep(d), B)` inside `Merge_I` — first block
  columns `inr _` (the columns of `B`), second block column `inl (inr 0)` (the row of `B`).
-/

namespace MittenQLDPC

open ZSZLPCodes

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- `Rep(d) ∈ R^{(d−1)×d}` with `e` at `(i, i)` and `(i, i+1)` and `0` elsewhere. -/
def repMat (d : ℕ) : Matrix (Fin (d - 1)) (Fin d) (GA G) :=
  fun i j => if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0

/-- `η ∈ R^{1×(d+2)}`: `e` at the first column of `Rep(d)` and at the first column of the
`1 × 2` factor, `0` elsewhere. -/
def etaRow (d : ℕ) : Matrix (Fin 1) (Fin d ⊕ Fin 2) (GA G) :=
  fun _ j => match j with
    | Sum.inl k => if k.val = 0 then 1 else 0
    | Sum.inr k => if k = 0 then 1 else 0

/-- `[Rep(d) ⊕ M ; η]` for a `1 × 2` matrix `M` (Appendix E.2, p. 53). -/
def mergeFactor (d : ℕ) (M : Matrix (Fin 1) (Fin 2) (GA G)) :
    Matrix ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (GA G) :=
  Matrix.fromRows (Matrix.fromBlocks (repMat d) 0 0 M) (etaRow d)

/-- Qubits of the processor code `LP(A, B)` inside `Merge_II = LP([Rep(d) ⊕ A ; η_II], B)`. -/
def IsProcessorQubitII {d : ℕ}
    (q : LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G) : Prop :=
  match q with
  | Sum.inl ((i, _), _) => ∃ k, i = Sum.inr k
  | Sum.inr ((i, _), _) => ∃ k, i = Sum.inl (Sum.inr k)

/-- Qubits of the magic port `LP(Rep(d), B)` inside `Merge_I = LP(Rep(d), [Rep(d) ⊕ B ; η_I])`. -/
def IsPortQubitI {d : ℕ}
    (q : LPQubit (Fin (d - 1)) (Fin d) ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) G) : Prop :=
  match q with
  | Sum.inl ((_, j), _) => ∃ k, j = Sum.inr k
  | Sum.inr ((_, j), _) => ∃ k, j = Sum.inl (Sum.inr k)

end MittenQLDPC


