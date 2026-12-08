-- Prove2me | Definitions.hex_18.hex_4e.Def_TrotterError_Qubits
-- name    : TrotterError_Qubits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:50.697756+00:00
-- url     : https://prove2.me/theorems/184e8898-8291-5a57-a782-b17baa4352a5
-- title:
--   Operators on a register of qubits and the predicate 'acts nontrivially only on the qubits s'
-- statement:
--   For a finite set of qubits $V$, `QOp V` is the space of operators on $\mathbb C^{\{0,1\}^V}$ (matrices indexed by computational basis states $x:V\to\mathrm{Bool}$). `SupportedOn s X` says $X=X_s\otimes I$: there is a matrix $f$ on the qubits of $s$ with $\langle x|X|y\rangle=f(x|_s,y|_s)$ when $x,y$ agree outside $s$ and $0$ otherwise.
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Sections 4.1-4.2, (227) p. 59, (245) p. 62

import Definitions.hex_a9.hex_6f.Def_TrotterError_Basic

open scoped Matrix.Norms.L2Operator

namespace TrotterError

noncomputable section

/-! # Operators on a register of qubits and their supports
(arXiv:1912.08854v3, Sections 4.1-4.2, (62) p. 24, (227) p. 59, (245) p. 62)

A system of qubits indexed by a finite type `V` has Hilbert space `ℂ^{V → Bool}`; a computational
basis state is an assignment `x : V → Bool`. -/

/-- Operators on the qubits indexed by `V`: complex matrices over the computational basis. -/
abbrev QOp (V : Type) [Fintype V] [DecidableEq V] := Op (V → Bool)

open Classical in
/-- `X` acts nontrivially only on the qubits in `s` (it is `X_s ⊗ I` on the remaining qubits):
there is a matrix `f` on the qubits of `s` with `⟨x| X |y⟩ = f(x|_s, y|_s)` when `x` and `y` agree
outside `s`, and `⟨x| X |y⟩ = 0` otherwise. -/
def SupportedOn {V : Type} [Fintype V] [DecidableEq V] (s : Set V) (X : QOp V) : Prop :=
  ∃ f : (s → Bool) → (s → Bool) → ℂ, ∀ x y : V → Bool,
    X x y = if (∀ v, v ∉ s → x v = y v) then f (fun v => x v) (fun v => y v) else 0

end

end TrotterError


