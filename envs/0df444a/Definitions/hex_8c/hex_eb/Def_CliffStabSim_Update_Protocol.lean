-- Prove2me | Definitions.hex_8c.hex_eb.Def_CliffStabSim_Update_Protocol
-- name    : CliffStabSim_Update_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:37.004784+00:00
-- url     : https://prove2.me/theorems/8ceb803a-e5ab-5d0e-a1e1-020b86f8529d
-- title:
--   Protocol execution with Pauli-or-hook errors, the pivot update rule, and the zero-primary subgroup $B$
-- statement:
--   The protocol of Sec. VI B as a transition system on pairs (current state $\psi$, current generators $G_1',\dots,G_n'$), started at $(\psi_0,G_1,\dots,G_n)$.
--
--   1. **Standing assumptions of Sec. VI B.** The original generators are Hermitian, every $D_C(E_P)$ is a Pauli of weight at most one, all $D_C(E_P)$ mutually commute (Eq. (91)), and $\psi_0$ is a normalized state stabilized by every $G_j$.
--   2. **Pivot rule** (Eqs. (106)-(107)). For a measurement of $M$ with outcome $(-1)^b$ and a pivot $G_p'$ effectively anticommuting with $M$ on the pre-measurement state $\psi$: every other $G_j'$ that effectively anticommutes with $M$ becomes $G_j'G_p'$, and $G_p'$ becomes $(-1)^bM$.
--   3. **Execution.** A pair is reachable if it arises after finitely many steps of the following kinds:
--      - a Pauli-or-hook data error $E$: $\psi\mapsto E\psi$ and $G_j'\mapsto EG_j'E^\dagger$;
--      - a protocol measurement of a Hermitian effectively measured operator $M$ with an outcome $(-1)^b$ of nonzero Born probability, $\psi\mapsto\Pi_{(-1)^b}(M)\psi/\|\Pi_{(-1)^b}(M)\psi\|$; if some $G_p'$ effectively anticommutes with $M$ the generators are updated by the pivot rule with any such pivot, otherwise they are unchanged.
--   4. The **zero-primary subgroup** $B$ of the current generators (p. 20) consists of the elements of the current group with no primary part, i.e. of the form $i^uQ(c)$.
--
--   The execution makes precise the phrase "after any sequence of Pauli-or-hook errors and protocol measurements" used in Lemma 1, Propositions 2-5 and Theorem 1.
--
--   **Formalization Note** `Reach F ψ₀ ψ G` quantifies over every finite sequence, every pivot choice and every outcome of nonzero probability. The source's update of a deterministic measurement (group unchanged) is the `measOther` step; that a measurement with no effectively anticommuting generator is deterministic is a conclusion of Theorem 1, not part of the execution.
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. VI B, Eqs. (106)-(107), pp. 16-19; Sec. VI C, p. 20

import Mathlib
import Definitions.hex_8a.hex_7e.Def_CliffStabSim_Update_Factorization

open Matrix

/-!
arXiv:2609.16929v1, Sec. VI B, pp. 16-19: the standing assumptions of Sec. VI B (Hermitian
generators, Eq. (91), weight-one dressings, a stabilized initial state), the pivot update rule
(Eqs. (106)-(107)), and the protocol execution: any sequence of Pauli-or-hook data errors
(generators conjugated, `G'_j ↦ E G'_j E†`, state `ψ ↦ Eψ`) and protocol measurements of
Hermitian effectively measured operators (Born rule, every outcome of positive probability).
-/

namespace CliffStabSim.Update

variable {n : ℕ}

/-- The standing assumptions of Sec. VI B: the original generators are Hermitian; every dressing
`D_C(E_P)` is a Pauli of weight at most one; all `D_C(E_P)` mutually commute (Eq. (91)); and the
initial state `ψ₀` is normalized and stabilized by every original generator. -/
def StandingSetting (F : FactoredGens n) (ψ₀ : Vec n) : Prop :=
  (∀ j, (F.gen j)ᴴ = F.gen j) ∧
    (∀ D ∈ pauliDressings F, IsPauliWeightLE D 1) ∧
    (∀ D ∈ pauliDressings F, ∀ D' ∈ pauliDressings F, Commute D D') ∧
    IsUnitVec ψ₀ ∧ (∀ j, F.gen j *ᵥ ψ₀ = ψ₀)

open Classical in
/-- Eqs. (106)-(107), the pivot update for a measurement of `M` with outcome `(-1)^b` and pivot
`G'_p`: the pivot becomes `(-1)^b M`; every other generator that effectively anticommutes with
`M` on the pre-measurement state `ψ` becomes `G'_j G'_p`; the rest are unchanged. -/
noncomputable def pivotUpdate (G : Fin n → Op n) (M : Op n) (p : Fin n) (b : Bool) (ψ : Vec n) :
    Fin n → Op n :=
  fun j => if j = p then sgn b • M else if EffAnti M (G j) ψ then G j * G p else G j

/-- The protocol execution started from the state `ψ₀` and the original generators. A pair
`(ψ, G')` is reachable when it arises after some finite sequence of
* Pauli-or-hook data errors `E`: `ψ ↦ Eψ`, `G'_j ↦ E G'_j E†`;
* protocol measurements of a Hermitian effectively measured operator `M` with an outcome
  `(-1)^b` of nonzero Born probability, the state becoming `Π_b(M)ψ / ‖Π_b(M)ψ‖`; if some
  current generator `G'_p` effectively anticommutes with `M`, the generators are updated by the
  pivot rule with that pivot (any such `p`), otherwise they are unchanged. -/
inductive Reach (F : FactoredGens n) (ψ₀ : Vec n) : Vec n → (Fin n → Op n) → Prop
  | init : Reach F ψ₀ ψ₀ F.gen
  | error {ψ : Vec n} {G : Fin n → Op n} {E : Op n} :
      Reach F ψ₀ ψ G → E ∈ dataErrors F → Reach F ψ₀ (E *ᵥ ψ) (fun j => E * G j * Eᴴ)
  | measRandom {ψ : Vec n} {G : Fin n → Op n} {M : Op n} {p : Fin n} {b : Bool} :
      Reach F ψ₀ ψ G → M ∈ effMeasured F → Mᴴ = M → EffAnti M (G p) ψ →
      bornProb b M ψ ≠ 0 → Reach F ψ₀ (postState b M ψ) (pivotUpdate G M p b ψ)
  | measOther {ψ : Vec n} {G : Fin n → Op n} {M : Op n} {b : Bool} :
      Reach F ψ₀ ψ G → M ∈ effMeasured F → Mᴴ = M → (∀ j, ¬ EffAnti M (G j) ψ) →
      bornProb b M ψ ≠ 0 → Reach F ψ₀ (postState b M ψ) G

/-- `B` (Sec. VI C, p. 20): the zero-primary elements of the current group, i.e. the products of
current generators with no primary part, which are the phase times dressing-axis Paulis
`i^u Q(c)` lying in the current group. -/
def Bzp (Q : Fin n → ZMod 2 × ZMod 2) (G : Fin n → Op n) : Set (Op n) :=
  {A | A ∈ curGroup G ∧ ∃ (u : ℕ) (c : Fin n → ZMod 2), A = (Complex.I ^ u) • Qop Q c}

end CliffStabSim.Update


