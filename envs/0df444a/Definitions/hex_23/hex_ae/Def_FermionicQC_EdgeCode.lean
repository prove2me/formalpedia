-- Prove2me | Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode
-- name    : FermionicQC_EdgeCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:56.143556+00:00
-- url     : https://prove2.me/theorems/23ae723b-01d7-5063-b38a-dc4b1c98aca8
-- title:
--   Bₖ, Aⱼₖ (30), the edge-qubit code (35)-(36), Sⱼₖ, νⱼₖ (38), the presentation and the map µ
-- statement:
--   The graph $\Gamma=(M,E)$ is a simple graph on $\{0,\dots,m-1\}$; a qubit sits on every (unordered) edge.
--
--   - `bOp m k` $=B_k=-ic_{2k}c_{2k+1}$, `aOp m j k` $=A_{jk}=-ic_{2j}c_{2k}$ (Eq. (30)).
--   - `IsOrientation G ε`: $\varepsilon_{jk}=\pm1$ and $\varepsilon_{kj}=-\varepsilon_{jk}$ on edges; `IsEdgeOrder G rk`: $rk_k$ injective on the neighbours of $k$, $(l,k)<_k(j,k)$ iff $rk_k(l)<rk_k(j)$ (p. 15).
--   - `bTilde G k` $=\tilde B_k=\prod_{j:(j,k)\in E}\sigma^z_{jk}$; `aTilde G ε rk j k` $=\tilde A_{jk}=\varepsilon_{jk}\sigma^x_{jk}\prod_{l:(l,j)<_j(k,j)}\sigma^z_{lj}\prod_{s:(s,k)<_k(j,k)}\sigma^z_{sk}$ (Eq. (35)).
--   - `cycleOp G ε rk w` $=\tilde C=i^p\tilde A_{j_0j_1}\cdots\tilde A_{j_{p-1}j_0}$ for a closed walk $w$; `codeSpace G ε rk` $=L$, the vectors fixed by every $\tilde C$ (Eq. (36)).
--   - `edgesAt G j k` $=S_{jk}$; `IsSupportedOn V S`: $V=W\otimes I$ with $W$ on the qubits $S$; `IsElemGate`, `IsGateProduct V n` (at most $n$ one-qubit unitaries and CNOTs); `IsSymplecticGateOn S` ($H$, $\Lambda(i)$, $\Lambda(\sigma^x)$ on qubits of $S$).
--   - `nuMono t` $=A^{t_1}B'^{t_2}B''^{t_3}$ with $A=-ic_0c_2$, $B'=-ic_0c_1$, $B''=-ic_2c_3$; `nuMap G ε rk j k U` $=\nu_{jk}(U)$: the substitution $A\mapsto\tilde A_{jk}$, $B'\mapsto\tilde B_j$, $B''\mapsto\tilde B_k$ in $U=\sum_t\tfrac14\mathrm{tr}(M_t^\dagger U)M_t$ (Eq. (38)).
--   - `IsMuMap G ε rk J`: $J^\dagger J=1$, range of $J$ $=L$, $JB_k|_{H_0}=\tilde B_kJ$, $JA_{jk}|_{H_0}=\tilde A_{jk}J$ (p. 15).
--   - `PresGen`, `presImage`, `presLift`: the free algebra on $b_k$, $a_{jk}$ and the map $b_k\mapsto B_k$, $a_{jk}\mapsto A_{jk}$; `presRel` the relations (31)-(33) (without the Hermiticity relations, which say the generators are self-adjoint); `presRel34` adds $\prod_kb_k=1$ (34).
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, Eqs. (30)-(38) (pp. 14-15)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
# Superfast simulation on a graph: `B_k`, `A_jk`, the edge-qubit code (35)-(36), `ν_jk` (38)

Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8 (pp. 13-16).

The graph `Γ = (M, E)` is a simple graph `G` on `M = Fin m` (unoriented, no loops; `(j,k) ∈ E` iff `G.Adj j k`).
A qubit sits on each edge: the code qubits are indexed by `G.edgeSet` (unordered edges `s(j, k)`).
The arbitrary choices of p. 14-15 are an orientation `ε` (`ε_kj = -ε_jk = ±1` on edges) and, for every vertex
`k`, a linear order `<_k` of the incident edges, encoded by an injective rank `rk k` on the neighbours of `k`
(`(l, k) <_k (j, k)` iff `rk k l < rk k j`); every linear order arises this way.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

variable {m : ℕ}

/-- Eq. (30): `B_k = -i c_{2k} c_{2k+1}` on `m` LFMs. -/
def bOp (m : ℕ) (k : Fin m) : Op m :=
  (-Complex.I) • (cAt m (2 * k.val) * cAt m (2 * k.val + 1))

/-- Eq. (30): `A_jk = -i c_{2j} c_{2k}` on `m` LFMs (used for `j ≠ k`). -/
def aOp (m : ℕ) (j k : Fin m) : Op m :=
  (-Complex.I) • (cAt m (2 * j.val) * cAt m (2 * k.val))

/-- An orientation of the edges (p. 14-15): `ε_jk = ±1` and `ε_kj = -ε_jk` for every edge `(j, k)`. -/
def IsOrientation (G : SimpleGraph (Fin m)) (ε : Fin m → Fin m → ℤ) : Prop :=
  ∀ j k, G.Adj j k → (ε j k = 1 ∨ ε j k = -1) ∧ ε k j = -ε j k

/-- Vertex-wise linear orders of the incident edges (p. 15): `rk k` is injective on the neighbours of `k`. -/
def IsEdgeOrder (G : SimpleGraph (Fin m)) (rk : Fin m → Fin m → ℕ) : Prop :=
  ∀ k, Set.InjOn (rk k) (G.neighborSet k)

/-- Eq. (35): `B̃_k = ∏_{j : (j,k) ∈ E} σ^z_{jk}` on the edge qubits. -/
def bTilde (G : SimpleGraph (Fin m)) (k : Fin m) : EOp G.edgeSet :=
  pauliOn (fun e : G.edgeSet => if k ∈ (e : Sym2 (Fin m)) then pauliZ else 1)

/-- Eq. (35): `Ã_jk = ε_jk σ^x_{jk} ∏_{l : (l,j) <_j (k,j)} σ^z_{lj} ∏_{s : (s,k) <_k (j,k)} σ^z_{sk}` (the three sets
of edges are pairwise disjoint). -/
def aTilde (G : SimpleGraph (Fin m)) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ) (j k : Fin m) :
    EOp G.edgeSet :=
  ((ε j k : ℤ) : ℂ) • pauliOn (fun e : G.edgeSet =>
    if (e : Sym2 (Fin m)) = s(j, k) then pauliX
    else if (∃ l, (e : Sym2 (Fin m)) = s(l, j) ∧ rk j l < rk j k) ∨
        (∃ s, (e : Sym2 (Fin m)) = s(s, k) ∧ rk k s < rk k j) then pauliZ
    else 1)

/-- Eq. (36): `C̃_{j_0, …, j_{p-1}} = i^p Ã_{j_0 j_1} Ã_{j_1 j_2} ⋯ Ã_{j_{p-1} j_0}` for the closed path (closed walk)
`w = (j_0, j_1, …, j_{p-1}, j_0)`. -/
def cycleOp (G : SimpleGraph (Fin m)) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ) {v : Fin m}
    (w : G.Walk v v) : EOp G.edgeSet :=
  (Complex.I ^ w.length) • (w.darts.map (fun d => aTilde G ε rk d.fst d.snd)).prod

/-- Eq. (36): the code subspace `L = {ψ | C̃ ψ = ψ for every closed path}` of the edge qubits. -/
def codeSpace (G : SimpleGraph (Fin m)) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ) :
    Submodule ℂ ((G.edgeSet → Fin 2) → ℂ) :=
  ⨅ (v : Fin m) (w : G.Walk v v), LinearMap.ker ((cycleOp G ε rk w).mulVecLin - LinearMap.id)

/-- `S_jk` (p. 15): the edge qubits incident to `j` or `k`. -/
def edgesAt (G : SimpleGraph (Fin m)) (j k : Fin m) : Set G.edgeSet :=
  {e | j ∈ (e : Sym2 (Fin m)) ∨ k ∈ (e : Sym2 (Fin m))}

/-- An operator on the qubits `E` acts only on the qubits `S`: it is `W ⊗ I_{E∖S}` for an operator `W` on `S`. -/
def IsSupportedOn {E : Type} [Fintype E] (V : EOp E) (S : Set E) : Prop :=
  ∃ W : Matrix (S → Fin 2) (S → Fin 2) ℂ, ∀ x y : E → Fin 2,
    V x y = if ∀ e, e ∉ S → x e = y e then W (fun e => x e) (fun e => y e) else 0

/-- One-qubit and two-qubit gate applications: a one-qubit unitary `u[e]` or `CNOT[e, f]` (`e ≠ f`). -/
def IsElemGate {E : Type} [Fintype E] (g : EOp E) : Prop :=
  (∃ (e : E) (u : Matrix (Fin 2) (Fin 2) ℂ), u ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧ g = qubitApply (op1 u) ![e]) ∨
    ∃ e f : E, e ≠ f ∧ g = gate2 cnot e f

/-- `V` is a product of at most `n` one- and two-qubit gate applications. -/
def IsGateProduct {E : Type} [Fintype E] (V : EOp E) (n : ℕ) : Prop :=
  ∃ L : List (EOp E), L.length ≤ n ∧ (∀ g ∈ L, IsElemGate g) ∧ V = L.prod

/-- The symplectic gates `H`, `Λ(σ^x)`, `Λ(i)` of p. 16 applied to qubits of `S`. -/
def IsSymplecticGateOn {E : Type} [Fintype E] (S : Set E) (g : EOp E) : Prop :=
  (∃ e ∈ S, g = qubitApply (op1 hadamard) ![e] ∨ g = qubitApply (phaseCtrl Complex.I) ![e]) ∨
    ∃ e ∈ S, ∃ f ∈ S, e ≠ f ∧ g = gate2 cnot e f

/-- The monomial `A^{t_1} B′^{t_2} B″^{t_3}` on two LFMs, `A = -i c_0 c_2`, `B′ = -i c_0 c_1`, `B″ = -i c_2 c_3`
(p. 15). The eight monomials are an orthogonal basis of the parity-preserving operators on two LFMs. -/
def nuMono (t : Fin 2 × Fin 2 × Fin 2) : Op 2 :=
  aOp 2 0 1 ^ t.1.val * bOp 2 0 ^ t.2.1.val * bOp 2 1 ^ t.2.2.val

/-- Eq. (38): `ν_jk(U)`, the substitution `A ↦ Ã_jk`, `B′ ↦ B̃_j`, `B″ ↦ B̃_k` in the expansion
`U = ∑_t (tr(M_t† U)/4) M_t` of a parity-preserving two-LFM operator `U` in the monomials `M_t = nuMono t`. -/
def nuMap (G : SimpleGraph (Fin m)) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ) (j k : Fin m) (U : Op 2) :
    EOp G.edgeSet :=
  ∑ t : Fin 2 × Fin 2 × Fin 2, ((1 / 4 : ℂ) * ((nuMono t)ᴴ * U).trace) •
    (aTilde G ε rk j k ^ t.1.val * bTilde G j ^ t.2.1.val * bTilde G k ^ t.2.2.val)

/-- The data of p. 15: `J : H_0 → L` unitary onto the code subspace, with `J B_k|_{H_0} = B̃_k J` and
`J A_jk|_{H_0} = Ã_jk J` for every vertex `k` and every edge `(j, k)`. `J` is a matrix whose columns are indexed by
the basis of `H_0`; `Jᴴ J = 1` says it is an isometry. -/
def IsMuMap (G : SimpleGraph (Fin m)) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ)
    (J : Matrix (G.edgeSet → Fin 2) (EvenIdx m) ℂ) : Prop :=
  Jᴴ * J = 1 ∧ (∀ ψ, ψ ∈ codeSpace G ε rk ↔ ∃ φ, ψ = J *ᵥ φ) ∧
    (∀ k, J * restrictEven (bOp m k) = bTilde G k * J) ∧
    ∀ j k, G.Adj j k → J * restrictEven (aOp m j k) = aTilde G ε rk j k * J

/-- Generators of the presentation of p. 14: `b_k` for every vertex `k` and `a_jk` for every ordered edge `(j, k)`. -/
abbrev PresGen (G : SimpleGraph (Fin m)) := Fin m ⊕ {p : Fin m × Fin m // G.Adj p.1 p.2}

/-- The intended images: `b_k ↦ B_k`, `a_jk ↦ A_jk`. -/
def presImage (G : SimpleGraph (Fin m)) : PresGen G → Op m
  | Sum.inl k => bOp m k
  | Sum.inr p => aOp m p.1.1 p.1.2

/-- The algebra map from the free algebra on the generators to the operators on `m` LFMs. -/
def presLift (G : SimpleGraph (Fin m)) : FreeAlgebra ℂ (PresGen G) →ₐ[ℂ] Op m :=
  FreeAlgebra.lift ℂ (presImage G)

/-- The relations (31)-(33) on the generators (the Hermiticity relations of (31) are the self-adjointness of the
generators and are not algebra relations): `b_k² = 1`, `a_jk² = 1`, `a_kj = -a_jk`, `b_k b_l = b_l b_k`,
`a_jk b_l = (-1)^{δ_jl + δ_kl} b_l a_jk`, `a_jk a_ls = (-1)^{δ_jl + δ_js + δ_kl + δ_ks} a_ls a_jk`, and
`i^p a_{j_0 j_1} ⋯ a_{j_{p-1} j_0} = 1` for every closed path. -/
def presRel (G : SimpleGraph (Fin m)) (x y : FreeAlgebra ℂ (PresGen G)) : Prop :=
  (∃ k, x = FreeAlgebra.ι ℂ (Sum.inl k) * FreeAlgebra.ι ℂ (Sum.inl k) ∧ y = 1) ∨
  (∃ p, x = FreeAlgebra.ι ℂ (Sum.inr p) * FreeAlgebra.ι ℂ (Sum.inr p) ∧ y = 1) ∨
  (∃ p q : {p : Fin m × Fin m // G.Adj p.1 p.2}, q.1 = p.1.swap ∧
    x = FreeAlgebra.ι ℂ (Sum.inr q) ∧ y = -FreeAlgebra.ι ℂ (Sum.inr p)) ∨
  (∃ k l, x = FreeAlgebra.ι ℂ (Sum.inl k) * FreeAlgebra.ι ℂ (Sum.inl l) ∧
    y = FreeAlgebra.ι ℂ (Sum.inl l) * FreeAlgebra.ι ℂ (Sum.inl k)) ∨
  (∃ (p : {p : Fin m × Fin m // G.Adj p.1 p.2}) (l : Fin m),
    x = FreeAlgebra.ι ℂ (Sum.inr p) * FreeAlgebra.ι ℂ (Sum.inl l) ∧
    y = ((-1 : ℂ) ^ ((if p.1.1 = l then 1 else 0) + (if p.1.2 = l then 1 else 0))) •
      (FreeAlgebra.ι ℂ (Sum.inl l) * FreeAlgebra.ι ℂ (Sum.inr p))) ∨
  (∃ p q : {p : Fin m × Fin m // G.Adj p.1 p.2},
    x = FreeAlgebra.ι ℂ (Sum.inr p) * FreeAlgebra.ι ℂ (Sum.inr q) ∧
    y = ((-1 : ℂ) ^ ((if p.1.1 = q.1.1 then 1 else 0) + (if p.1.1 = q.1.2 then 1 else 0) +
        (if p.1.2 = q.1.1 then 1 else 0) + (if p.1.2 = q.1.2 then 1 else 0))) •
      (FreeAlgebra.ι ℂ (Sum.inr q) * FreeAlgebra.ι ℂ (Sum.inr p))) ∨
  (∃ (v : Fin m) (w : G.Walk v v),
    x = (Complex.I ^ w.length) •
      (w.darts.map (fun d => FreeAlgebra.ι ℂ (Sum.inr ⟨d.toProd, d.adj⟩))).prod ∧ y = 1)

/-- The relations (31)-(34): (31)-(33) together with `∏_k b_k = 1` (Eq. (34)). -/
def presRel34 (G : SimpleGraph (Fin m)) (x y : FreeAlgebra ℂ (PresGen G)) : Prop :=
  presRel G x y ∨ (x = (List.ofFn (fun k : Fin m => FreeAlgebra.ι ℂ (Sum.inl k))).prod ∧ y = 1)

end FermionicQC


