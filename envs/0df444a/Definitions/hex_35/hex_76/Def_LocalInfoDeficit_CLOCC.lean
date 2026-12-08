-- Prove2me | Definitions.hex_35.hex_76.Def_LocalInfoDeficit_CLOCC
-- name    : LocalInfoDeficit_CLOCC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:22.190478+00:00
-- url     : https://prove2.me/theorems/3576766a-0fcb-5abf-adba-27580d576664
-- title:
--   CLOCC protocols (Definition 1): local unitaries and sending subsystems down a dephasing channel
-- statement:
--   A **CLOCC protocol** is a finite sequence of elementary steps acting on a pair (state, allocation):
--
--   1. **Local unitary**: a party $X$ applies a unitary $V$ to subsystems $T$ that it holds, $\rho\mapsto(V\otimes1)\rho(V\otimes1)^\dagger$. The allocation is unchanged.
--   2. **Sending subsystems down a completely dephasing channel**: a party $X$ dephases subsystems $T$ that it holds in an orthonormal basis $(e_t)$ of $\bigotimes_{j\in T}\mathbb C^{d_j}$ with the rank-one projectors $|e_t\rangle\langle e_t|$ (eq. (4)), $\rho\mapsto\sum_t(|e_t\rangle\langle e_t|\otimes1)\rho(|e_t\rangle\langle e_t|\otimes1)$, and the subsystems $T$ pass to a party $Y$. $Y=X$ is a local dephasing ((iia), p. 7).
--
--   Each step must be legal for the allocation current when it is applied. There are no ancillas, no partial traces and no measurement records: the total space is fixed and subsystems are only reallocated, so a party may end with nothing. $\Lambda(\rho)$ is the final state, and the final allocation $\mathrm{own}_\Lambda$ depends only on the protocol.
--
--   **Formalization Note** The basis of a dephasing step is given by the columns of a unitary matrix $W$; legality requires $W$ (resp. $V$) to be unitary and every $j\in T$ to be held by the acting party. A step with $T=\emptyset$ does nothing.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Definition 1 and (iia)-(iib), pp. 6-7

import Mathlib
import Definitions.hex_1c.hex_bd.Def_LocalInfoDeficit_Config

open Matrix

namespace LocalInfoDeficit

/-!
# CLOCC protocols (Definition 1)

arXiv:quant-ph/0410090v1, Definition 1 (pp. 6-7) and the decomposition (iia)-(iib) (p. 7).

A CLOCC protocol is a finite list of elementary steps acting on a pair (state, allocation):

* `Step.unitary X T V` — **local unitary**: party `X` applies the unitary `V` to subsystems `T` it
  holds (`ρ ↦ (V ⊗ 1) ρ (V ⊗ 1)†`); the allocation is unchanged.
* `Step.send X Y T W` — **sending subsystems down a completely dephasing channel**: party `X`
  dephases the subsystems `T` it holds in the orthonormal basis `(e_t)` of `⊗_{j∈T} ℂ^{d j}` given
  by the columns of the unitary `W` (rank-one projectors `|e_t⟩⟨e_t|`, eq. (4)),
  `ρ ↦ Σ_t (|e_t⟩⟨e_t| ⊗ 1) ρ (|e_t⟩⟨e_t| ⊗ 1)`, and the subsystems `T` pass to party `Y`
  (`Y = X` is the local dephasing (iia)).

Nothing else is allowed: no ancilla, no partial trace, no measurement record, so the total space
is fixed and subsystems are only reallocated. `Protocol.Valid own l` says each step is legal for
the allocation current when it is applied (a party acts only on subsystems it holds and uses a
unitary); `Protocol.run l ρ` is the final state `Λ(ρ)` and `Protocol.finalOwn own l` the final
allocation, which depends only on the protocol.
-/

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The full dephasing of the subsystems `T` in the orthonormal basis formed by the columns of `W`:
`ρ ↦ Σ_t (|e_t⟩⟨e_t| ⊗ 1) ρ (|e_t⟩⟨e_t| ⊗ 1)`, `e_t` the `t`-th column of `W` (eq. (4)). -/
def dephaseIn {d : J → ℕ} (T : Finset J) (W : Matrix (Sub d T) (Sub d T) ℂ)
    (ρ : Matrix (Sp d) (Sp d) ℂ) : Matrix (Sp d) (Sp d) ℂ :=
  ∑ t : Sub d T,
    embedOn T (Matrix.of fun a b => W a t * star (W b t)) * ρ *
      embedOn T (Matrix.of fun a b => W a t * star (W b t))

/-- An elementary CLOCC step (Definition 1): a local unitary, or a dephasing-channel send. -/
inductive Step (P : Type) (d : J → ℕ) : Type where
  /-- Party `X` applies the matrix `V` to its subsystems `T`. -/
  | unitary (X : P) (T : Finset J) (V : Matrix (Sub d T) (Sub d T) ℂ)
  /-- Party `X` dephases its subsystems `T` in the basis of the columns of `W` and sends them to `Y`. -/
  | send (X Y : P) (T : Finset J) (W : Matrix (Sub d T) (Sub d T) ℂ)

namespace Step

variable {P : Type} {d : J → ℕ}

/-- Legality of a step under the current allocation `own`: the matrix is unitary and the acting
party holds every subsystem it acts on. -/
def Valid (own : J → P) : Step P d → Prop
  | unitary X T V => V ∈ Matrix.unitaryGroup (Sub d T) ℂ ∧ ∀ j ∈ T, own j = X
  | send X _ T W => W ∈ Matrix.unitaryGroup (Sub d T) ℂ ∧ ∀ j ∈ T, own j = X

/-- The action of a step on the state. -/
def act : Step P d → Matrix (Sp d) (Sp d) ℂ → Matrix (Sp d) (Sp d) ℂ
  | unitary _ T V, ρ => embedOn T V * ρ * (embedOn T V)ᴴ
  | send _ _ T W, ρ => dephaseIn T W ρ

/-- The action of a step on the allocation: a send passes the subsystems `T` to the recipient. -/
def move : Step P d → (J → P) → (J → P)
  | unitary _ _ _, own => own
  | send _ Y T _, own => fun j => if j ∈ T then Y else own j

end Step

/-- A CLOCC protocol: a finite list of elementary steps, applied left to right. -/
abbrev Protocol (P : Type) (d : J → ℕ) : Type := List (Step P d)

namespace Protocol

variable {P : Type} {d : J → ℕ}

/-- Every step is legal for the allocation current when it is applied. -/
def Valid : (J → P) → Protocol P d → Prop
  | _, [] => True
  | own, s :: l => s.Valid own ∧ Valid (s.move own) l

/-- The final state `Λ(ρ)` of the protocol. -/
def run : Protocol P d → Matrix (Sp d) (Sp d) ℂ → Matrix (Sp d) (Sp d) ℂ
  | [], ρ => ρ
  | s :: l, ρ => run l (s.act ρ)

/-- The final allocation of the protocol started from the allocation `own`. -/
def finalOwn : (J → P) → Protocol P d → (J → P)
  | own, [] => own
  | own, s :: l => finalOwn (s.move own) l

end Protocol

end LocalInfoDeficit


