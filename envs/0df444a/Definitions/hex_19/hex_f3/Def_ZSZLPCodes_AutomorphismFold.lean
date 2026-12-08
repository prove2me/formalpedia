-- Prove2me | Definitions.hex_19.hex_f3.Def_ZSZLPCodes_AutomorphismFold
-- name    : ZSZLPCodes_AutomorphismFold
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:06.450504+00:00
-- url     : https://prove2.me/theorems/19f3d71e-b186-5cca-87b6-1fb0403f77c5
-- title:
--   The automorphism fold: $\theta(g)=\phi(g^{-1})$, $P_\theta$, $P_\theta^{\oplus k}$, $\Pi_{23}$ and the seeds $c=\phi(\bar a)$, $d=\phi(\bar b)$
-- statement:
--   For a group automorphism $\phi$ of $G$ (Section 4):
--
--   * $\theta(g)=\phi(g^{-1})$ (eq. (36)), an antiautomorphism;
--   * $P_\theta$ is the permutation matrix $|h\rangle\mapsto|\theta(h)\rangle$, i.e. $(P_\theta)_{g,h}=1$ iff $g=\theta(h)$;
--   * $P^{\oplus k}$ is the block-diagonal matrix with $k$ copies of $P$;
--   * $\Pi_{23}$ is the permutation matrix on the five data blocks that exchanges $Q_2$ and $Q_3$ (eq. (35)); acting on the right of a check matrix it swaps its second and third block columns;
--   * $\phi$ acts on $\mathbb F_2[G]$ by $\phi(\sum_g p_g g)=\sum_g p_g\phi(g)$, and the automorphism-fold seeds are $c=\phi(\bar a)$, $d=\phi(\bar b)$ (eq. (38)).
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 4, eqs. (35)–(38), pp. 26–27

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra

namespace ZSZLPCodes

/-!
# The automorphism fold: `θ`, `P_θ`, `P_θ^{⊕k}`, `Π₂₃` and the seeds `c = ϕ(ā)`, `d = ϕ(b̄)`

arXiv:2607.27644v1, Section 4, eqs. (35)–(38) (pp. 26–27).

For a group automorphism `ϕ`, `θ(g) = ϕ(g⁻¹)` (eq. (36)) and `P_θ` is the permutation matrix
`|h⟩ ↦ |θ(h)⟩`. `P_θ^{⊕k}` is block diagonal on `k` blocks and `Π₂₃` exchanges the data blocks
`Q2` and `Q3` (eq. (35); columns `1` and `2` of `Fin 5`). It acts on the right of a check matrix:
`(H Π₂₃)` has the block columns of `H` with `Q2 ↔ Q3`.
-/

variable {G : Type*} [Group G]

/-- `θ(g) = ϕ(g⁻¹)` (eq. (36)). -/
def theta (ϕ : G ≃* G) (g : G) : G := ϕ g⁻¹

open Classical in
/-- `P_θ`: the permutation matrix of `θ` on the group-indexed basis, `P_θ |h⟩ = |θ(h)⟩`,
i.e. `(P_θ)_{g,h} = 1` iff `g = θ(h)`. -/
noncomputable def Ptheta (ϕ : G ≃* G) : Matrix G G (ZMod 2) :=
  fun g h => if g = theta ϕ h then 1 else 0

open Classical in
/-- `P^{⊕k}`: the block-diagonal matrix with `k` copies of `P` on the diagonal. -/
noncomputable def blockDiag (k : ℕ) (P : Matrix G G (ZMod 2)) :
    Matrix (Fin k × G) (Fin k × G) (ZMod 2) :=
  fun r c => if r.1 = c.1 then P r.2 c.2 else 0

open Classical in
/-- `Π₂₃`: the permutation matrix exchanging data blocks `Q2` and `Q3` (indices `1, 2` of `Fin 5`),
`(Π₂₃)_{(i,g),(j,h)} = 1` iff `g = h` and `i = swap₂₃ j`. -/
noncomputable def Pi23 : Matrix (Fin 5 × G) (Fin 5 × G) (ZMod 2) :=
  fun r c => if r.2 = c.2 ∧ r.1 = Equiv.swap (1 : Fin 5) 2 c.1 then 1 else 0

/-- `ϕ` applied to a group-algebra element, `ϕ(Σ p_g g) = Σ p_g ϕ(g)`. -/
noncomputable def mapAut (ϕ : G ≃* G) (p : GA G) : GA G := MonoidAlgebra.mapDomain ϕ p

/-- The automorphism-fold right seeds (eq. (38)): `c = ϕ(ā)` (and `d = ϕ(b̄)` with `b` for `a`). -/
noncomputable def foldSeed (ϕ : G ≃* G) (a : GA G) : GA G := mapAut ϕ (antipode a)

end ZSZLPCodes


