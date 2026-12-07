-- Prove2me | Definitions.hex_58.hex_31.Def_QCEquivAnd_Comm
-- name    : QCEquivAnd_Comm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:15.233432+00:00
-- url     : https://prove2.me/theorems/5831e1c5-ca8c-5924-9b90-3e37477e2068
-- title:
--   And-functions $f\circ\mathrm{And}_2$ and the communication complexities $D^{cc}$, $R^{cc}$, $Q^{cc}$
-- statement:
--   For $f:\{0,1\}^n\to\{0,1\}$ the **And-function** is the two-party function
--   $$F(x,y)=(f\circ\mathrm{And}_2)(x,y)=f(x_1\wedge y_1,\dots,x_n\wedge y_n),$$
--   Alice holding $x$ and Bob holding $y$; its communication matrix is $M_F(x,y)=F(x,y)\in\{0,1\}$.
--
--   1. $D^{cc}(F)$: the least worst-case number of bits exchanged by a deterministic protocol (a protocol tree in which each node's bit is computed by its owner from their own input) whose output is $F(x,y)$ on every input.
--   2. $R^{cc}(F)$: the least worst-case cost of a public-coin randomized protocol whose output differs from $F(x,y)$ with probability at most $1/3$ on every input.
--   3. $Q^{cc}(F)$: the least number of qubits communicated by a quantum protocol with unlimited prior shared entanglement whose output is wrong with probability at most $1/3$ on every input.
--
--   These are the three measures compared in Theorem 1.2.
--
--   **Formalization Note** Protocol trees are the published `PermInvCC.ProtoTree`; $R^{cc}$ and $Q^{cc}$ are the published `PermInvCC.Rpub` and `PermInvCC.Qstar` applied to the total function $F$. In `Qstar` the prior entanglement is an arbitrary input-independent state on finitely many qubits, messages alternate and may be empty, and Bob measures the output qubit. The infima are over nonempty sets (Alice can send her input).
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 2 (And-functions), p. 9 (Dcc, Rcc, Qcc)

import Mathlib
import Definitions.hex_28.hex_09.Def_QCEquivAnd_Poly
import Definitions.hex_8e.hex_cd.Def_PermInvCC_ProtoTree
import Definitions.hex_dc.hex_93.Def_PermInvCC_Rpub
import Definitions.hex_74.hex_83.Def_PermInvCC_Qstar

/-!
# And-functions and the communication complexities `Dcc`, `Rcc`, `Qcc`

arXiv:2606.03249v1, Section 1, p. 2 (And-functions), Section 2, p. 9 (communication complexity).

Conventions.
* `F = f ∘ And2 : {0,1}^n × {0,1}^n → {0,1}`, `F(x,y) = f(x₁∧y₁, …, x_n∧y_n)`; Alice holds `x`,
  Bob holds `y`.
* Deterministic protocols are the published `PermInvCC.ProtoTree` (one bit per node, sent by
  Alice or Bob as a function of their own input; the leaf label is the output); the cost is the
  depth.
* `Rcc` is the published `PermInvCC.Rpub` (public-coin, error `≤ 1/3` on every input) and `Qcc`
  the published `PermInvCC.Qstar` (quantum, arbitrary prior entanglement, error `≤ 1/3` on every
  input, cost = number of qubits communicated), both applied to the total function `F`.
-/

noncomputable section

namespace QCEquivAnd

/-- The And-function `f ∘ And2 : (x, y) ↦ f(x₁ ∧ y₁, …, x_n ∧ y_n)` (p. 2, p. 12). -/
def andFun {n : ℕ} (f : Cube (Fin n) → Bool) : Cube (Fin n) → Cube (Fin n) → Bool :=
  fun x y => f fun i => x i && y i

/-- The communication matrix `M_F(x, y) = F(x, y) ∈ {0,1}` (Definition 2.5, p. 9). -/
def commMatrix {X Y : Type*} (F : X → Y → Bool) : Matrix X Y ℝ := fun x y => bit (F x y)

/-- Deterministic communication complexity `Dcc(F)` (p. 9): the minimum, over deterministic
protocols that always output `F(x, y)`, of the worst-case number of bits exchanged (the depth of
the protocol tree). -/
def Dcc {X Y : Type} (F : X → Y → Bool) : ℕ :=
  sInf {c : ℕ | ∃ P : PermInvCC.ProtoTree X Y Bool, P.depth ≤ c ∧ ∀ x y, P.eval x y = F x y}

/-- Public-coin randomized communication complexity `Rcc(F)` with error at most `1/3` (p. 9):
the published `PermInvCC.Rpub` of the total function `F`. -/
def Rcc {X Y : Type} (F : X → Y → Bool) : ℕ := PermInvCC.Rpub fun x y => some (F x y)

/-- Bounded-error (error at most `1/3`) quantum communication complexity `Qcc(F)` in the model
with unlimited prior shared entanglement (p. 9): the published `PermInvCC.Qstar` of the total
function `F`. -/
def Qcc {X Y : Type} (F : X → Y → Bool) : ℕ := PermInvCC.Qstar fun x y => some (F x y)

end QCEquivAnd


