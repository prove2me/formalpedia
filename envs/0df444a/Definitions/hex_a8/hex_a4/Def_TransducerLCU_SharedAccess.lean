-- Prove2me | Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess
-- name    : TransducerLCU_SharedAccess
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:02.441296+00:00
-- url     : https://prove2.me/theorems/a8a42a35-b0d1-5983-b93e-ae03b2aec101
-- title:
--   Shared primitive access (Assumption 2.1): circuit descriptions $U_j=G_j^{[C_j]}Q_j^{[C_j]}\cdots Q_j^{[1]}G_j^{[0]}$ and the coherent select $\mathrm{Sel}_Q$
-- statement:
--   **Assumption 2.1.** Each circuit $U_j$ ($j$ in a finite index set) has a known description $U_j=G_j^{[C_j]}Q_j^{[C_j]}\cdots G_j^{[1]}Q_j^{[1]}G_j^{[0]}$. The $G_j^{[k]}$ are known oracle-free unitaries, and each oracle slot $Q_j^{[k]}$ is one of $P_1,\dots,P_r,P_1^\dagger,\dots,P_r^\dagger$ for a fixed finite family of hidden primitive oracles.
--
--   The public data are the $C_j$, the gates and the slot labels (which primitive, adjoint or not). The hidden data are the primitives. All circuits and primitives act on one common register, signal $\otimes$ system (a primitive on a sub-register is the case $P\otimes I$).
--
--   The coherent select is $\mathrm{Sel}_Q=\sum_{j,k}|j,k\rangle\langle j,k|\otimes Q_j^{[k]}$ on $\{(j,k)\}\otimes$ register. Assumption 2.1 says it costs $O(1)$ primitive queries. $C_{\max}=\max_jC_j$.
-- source:
--   arXiv:2609.40073v1, Assumption 2.1, p. 10

import Mathlib
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit

open Matrix

noncomputable section

namespace TransducerLCU

/-!
# Shared primitive access (Assumption 2.1) and the coherent select `Sel_Q`

arXiv:2609.40073v1, Assumption 2.1, p. 10.

Each circuit `U_j` (`j` in a finite index type `Ix`, `J = |Ix|`) has a known description
`U_j = G_j^[C_j] Q_j^[C_j] ⋯ G_j^[1] Q_j^[1] G_j^[0]` with known oracle-free unitaries `G_j^[k]` and
oracle slots `Q_j^[k] ∈ {P_1, …, P_r, P_1†, …, P_r†}` from a fixed finite family of hidden primitive
oracles. The public data (`SharedCircuits`) are the lengths `C_j`, the gates and the slot labels
(primitive index, adjoint flag); the hidden data are the primitives `P : Fin r → Matrix W W ℂ`.

All circuits act on one common register `W` (signal ⊗ system after padding), and so do the
primitives (a primitive on a sub-register is the case `P ⊗ I`). In Lean the slot `Q_j^[k]` is
`Q P j k'` with `k' : Fin C_j` standing for `k = k' + 1`.

The coherent select `Sel_Q = Σ_{j,k} |j,k⟩⟨j,k| ⊗ Q_j^[k]` acts on `SelIdx × W` with
`SelIdx = Σ_j Fin C_j` (pairs `(j, k)`); Assumption 2.1 posits that it costs `O(1)` primitive
queries.
-/

/-- Public circuit descriptions of Assumption 2.1 for circuits indexed by `Ix` on the register `W`,
over `r` hidden primitive oracles. -/
structure SharedCircuits (W : Type) [Fintype W] [DecidableEq W] (Ix : Type) (r : ℕ) where
  /-- The number `C_j` of oracle slots of `U_j`. -/
  C : Ix → ℕ
  /-- The known oracle-free gates `G_j^[0], …, G_j^[C_j]`. -/
  G : ∀ j, Fin (C j + 1) → Matrix W W ℂ
  /-- The gates are unitary. -/
  G_unitary : ∀ j k, G j k ∈ Matrix.unitaryGroup W ℂ
  /-- The label of slot `Q_j^[k+1]`: which primitive, and whether it is its adjoint. -/
  label : ∀ j, Fin (C j) → Fin r × Bool

namespace SharedCircuits

variable {W : Type} [Fintype W] [DecidableEq W] {Ix : Type} [Fintype Ix] [DecidableEq Ix] {r : ℕ}

/-- The oracle slot `Q_j^[k+1]` instantiated at the primitives `P`. -/
def Q (D : SharedCircuits W Ix r) (P : Fin r → Matrix W W ℂ) (j : Ix) (k : Fin (D.C j)) :
    Matrix W W ℂ :=
  if (D.label j k).2 then (P (D.label j k).1)ᴴ else P (D.label j k).1

/-- The circuit `U_j = G_j^[C_j] Q_j^[C_j] ⋯ G_j^[1] Q_j^[1] G_j^[0]` instantiated at `P`. -/
def U (D : SharedCircuits W Ix r) (P : Fin r → Matrix W W ℂ) (j : Ix) : Matrix W W ℂ :=
  circuitProd (D.G j) (D.Q P j)

/-- The index set `{(j, k)}` of the coherent select. -/
abbrev SelIdx (D : SharedCircuits W Ix r) : Type := Σ j : Ix, Fin (D.C j)

/-- The coherent select `Sel_Q = Σ_{j,k} |j,k⟩⟨j,k| ⊗ Q_j^[k]` on `SelIdx × W`. -/
def selQ (D : SharedCircuits W Ix r) (P : Fin r → Matrix W W ℂ) :
    Matrix (D.SelIdx × W) (D.SelIdx × W) ℂ :=
  fun x y => if x.1 = y.1 then D.Q P x.1.1 x.1.2 x.2 y.2 else 0

/-- `C_max = max_j C_j`. -/
def Cmax (D : SharedCircuits W Ix r) : ℕ := Finset.univ.sup D.C

end SharedCircuits

end TransducerLCU


