-- Prove2me | Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
-- name    : LinTimeQEC_ZGraph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:35.313083+00:00
-- url     : https://prove2.me/theorems/b89edc4a-f971-5c3c-9569-4c8f51d58666
-- title:
--   Lossless Z-graphs (Definitions 5.1 = 6.1) and the quantum error-reduction code of a Z-graph
-- statement:
--   A **Z-graph** is a simple bipartite graph with left vertices $L_1=[n]$, $L_2=[m]$, right vertices $R_1=[n]$, $R_2=[m]$, and edges only in $L_1\times R_2$, $R_1\times L_2$ and $L_2\times R_2$ (no $L_1$-$R_1$ edges).
--
--   **Degrees** $(\Delta_1,\Delta_2)$: $(L_1,R_2)$ and $(R_1,L_2)$ are $(\Delta_1,\Delta_1')$-biregular with $\Delta_1'=\frac nm\Delta_1$ ($L_1$, $R_1$ vertices have degree $\Delta_1$), and $(L_2,R_2)$ is $\Delta_2$-regular.
--
--   **Definition 5.1 = 6.1.** An $(n,m,\Delta_1,\Delta_2,\eta_1,\eta_2,\varepsilon_1,\varepsilon_2)$ **lossless Z-graph** is a Z-graph with these degrees such that for all $S_1\subseteq L_1$, $S_2\subseteq L_2$ with $|S_1|\le\eta_1n$, $|S_2|\le\eta_2m$: $|N_{R_2}(S_1\cup S_2)|\ge(1-\varepsilon_1)\Delta_1|S_1|+(1-\varepsilon_2)\Delta_2|S_2|$ (143), and the same for $S_1\subseteq R_1$, $S_2\subseteq R_2$ and $N_{L_2}$ (144).
--
--   **The code of a Z-graph** (Section 5.1.3): $A$ (rows $R_2$, columns $L_1$), $B$ (rows $L_2$, columns $R_1$), $D$ (rows $L_2$, columns $R_2$) are the adjacency matrices of the three blocks, $C=AB^T+D^T$ (49), $H_X=(I\,|\,A\,|\,C)$, $H_Z=(D\,|\,B\,|\,I)$ on $m$ X-check, $n$ message, $m$ Z-check qubits. For X errors $X_x$ (X-check qubits, vertices $R_2$), $X_q$ (message, $R_1$), $X_z$ (Z-check, $L_2$): $\sigma_z=DX_x+BX_q+X_z$ (59), $X_{Res}=A^TX_x+X_q$ (60). For Z errors $Z_x$ ($R_2$), $Z_q$ ($L_1$), $Z_z$ ($L_2$): $\sigma_x=Z_x+AZ_q+CZ_z$ (58), $Z_{Res}=Z_q+B^TZ_z$ (61). Message qubit $j$ is both $L_1$ vertex $j$ and $R_1$ vertex $j$.
--
--   **Formalization Note** p. 23 says "the rows and columns of $D$ correspond to the nodes in $R_2$ and $L_2$"; $H_Z=(D|B|I)$ (rows = Z-checks = rows of $B$ = $L_2$) and Algorithms 1-4 force rows $L_2$, columns $R_2$, which is used here (the $(L_2,R_2)$ block is $\Delta_2$-regular, so nothing else changes). Degrees are compared in $\mathbb R$ ($\Delta_1'=\frac nm\Delta_1$).
-- source:
--   arXiv:2603.04543v2, Definition 5.1, p. 23 = Definition 6.1, p. 32; Section 5.1, pp. 20-23, Eqs. (47)-(49), (58)-(61)

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli

set_option autoImplicit false

/-!
Lossless Z-graphs and the quantum error-reduction code of a Z-graph (Wills, Lin, Zhang,
Hsieh, arXiv:2603.04543v2, Definition 5.1, p. 23 = Definition 6.1, p. 32; Section 5.1,
pp. 20–23, Eqs. (47)–(49), (58)–(61)).
-/

namespace LinTimeQEC

/-- A Z-graph on left vertices `L1 = [n]`, `L2 = [m]` and right vertices `R1 = [n]`,
`R2 = [m]`, as a simple bipartite graph given by its three blocks of edges: `a i r` (an edge
`L1 i — R2 r`), `b j ℓ` (an edge `R1 j — L2 ℓ`) and `d ℓ r` (an edge `L2 ℓ — R2 r`). There are no
`L1 — R1` edges (Definition 5.1). -/
structure ZGraph (n m : ℕ) where
  /-- Edges between `L1` and `R2`. -/
  a : Fin n → Fin m → Bool
  /-- Edges between `R1` and `L2`. -/
  b : Fin n → Fin m → Bool
  /-- Edges between `L2` and `R2`. -/
  d : Fin m → Fin m → Bool

namespace ZGraph

variable {n m : ℕ} (G : ZGraph n m)

/-- The degree conditions of Definition 5.1: `(L1, R2)` and `(R1, L2)` are
`(Δ1, Δ1′)`-biregular with `Δ1′ = (n/m) Δ1`, and `(L2, R2)` is `Δ2`-regular. -/
def HasDegrees (Δ1 Δ2 : ℕ) : Prop :=
  (∀ i, (Finset.univ.filter fun r => G.a i r = true).card = Δ1) ∧
  (∀ r, ((Finset.univ.filter fun i => G.a i r = true).card : ℝ) = (n : ℝ) / m * Δ1) ∧
  (∀ j, (Finset.univ.filter fun ℓ => G.b j ℓ = true).card = Δ1) ∧
  (∀ ℓ, ((Finset.univ.filter fun j => G.b j ℓ = true).card : ℝ) = (n : ℝ) / m * Δ1) ∧
  (∀ ℓ, (Finset.univ.filter fun r => G.d ℓ r = true).card = Δ2) ∧
  (∀ r, (Finset.univ.filter fun ℓ => G.d ℓ r = true).card = Δ2)

/-- `N_{R2}(S1 ∪ S2)` for `S1 ⊆ L1`, `S2 ⊆ L2`. -/
def nbrR2 (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun r => (∃ i ∈ S1, G.a i r = true) ∨ (∃ ℓ ∈ S2, G.d ℓ r = true)

/-- `N_{L2}(S1 ∪ S2)` for `S1 ⊆ R1`, `S2 ⊆ R2`. -/
def nbrL2 (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun ℓ => (∃ j ∈ S1, G.b j ℓ = true) ∨ (∃ r ∈ S2, G.d ℓ r = true)

/-- The expansion properties (62)/(143) and (63)/(144). -/
def Expands (Δ1 Δ2 : ℕ) (η1 η2 ε1 ε2 : ℝ) : Prop :=
  (∀ (S1 : Finset (Fin n)) (S2 : Finset (Fin m)), (S1.card : ℝ) ≤ η1 * n →
      (S2.card : ℝ) ≤ η2 * m →
      ((G.nbrR2 S1 S2).card : ℝ) ≥ (1 - ε1) * Δ1 * S1.card + (1 - ε2) * Δ2 * S2.card) ∧
  (∀ (S1 : Finset (Fin n)) (S2 : Finset (Fin m)), (S1.card : ℝ) ≤ η1 * n →
      (S2.card : ℝ) ≤ η2 * m →
      ((G.nbrL2 S1 S2).card : ℝ) ≥ (1 - ε1) * Δ1 * S1.card + (1 - ε2) * Δ2 * S2.card)

/-! ### The code of a Z-graph (Section 5.1.3) -/

/-- `A`: rows `R2`, columns `L1`; the adjacency matrix of `(L1, R2)`. -/
def A : Matrix (Fin m) (Fin n) (ZMod 2) := fun r i => bitOf (G.a i r)

/-- `B`: rows `L2`, columns `R1`; the adjacency matrix of `(R1, L2)`. -/
def B : Matrix (Fin m) (Fin n) (ZMod 2) := fun ℓ j => bitOf (G.b j ℓ)

/-- `D`: rows `L2`, columns `R2`; the adjacency matrix of `(L2, R2)` (orientation as forced by
`HZ = (D | B | I)` and Eqs. (58)–(59); p. 23 prints the transpose). -/
def D : Matrix (Fin m) (Fin m) (ZMod 2) := fun ℓ r => bitOf (G.d ℓ r)

/-- `C = A Bᵀ + Dᵀ` (Eq. (49)); rows `R2`, columns `L2`. -/
def C : Matrix (Fin m) (Fin m) (ZMod 2) := G.A * G.B.transpose + G.D.transpose

/-- `HX = (I | A | C)` on the `m` X-check, `n` message and `m` Z-check qubits (Eq. (64)). -/
def HX : Matrix (Fin m) (Fin m ⊕ Fin n ⊕ Fin m) (ZMod 2) :=
  fun r q => Sum.elim (fun r' => if r = r' then 1 else 0)
    (Sum.elim (fun i => G.A r i) (fun ℓ => G.C r ℓ)) q

/-- `HZ = (D | B | I)` (Eq. (65)). -/
def HZ : Matrix (Fin m) (Fin m ⊕ Fin n ⊕ Fin m) (ZMod 2) :=
  fun ℓ q => Sum.elim (fun r => G.D ℓ r)
    (Sum.elim (fun j => G.B ℓ j) (fun ℓ' => if ℓ = ℓ' then 1 else 0)) q

/-- The Z-syndrome `σz = D·Xx + B·Xq + Xz` (Eq. (59)), on `L2`, for X errors `Xx` (X-check
qubits, vertices `R2`), `Xq` (message qubits, `R1`), `Xz` (Z-check qubits, `L2`). -/
def sigmaZ (Xx : Fin m → ZMod 2) (Xq : Fin n → ZMod 2) (Xz : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  G.D.mulVec Xx + G.B.mulVec Xq + Xz

/-- The residual X error on the message qubits `XRes = Aᵀ·Xx + Xq` (Eq. (60)). -/
def xRes (Xx : Fin m → ZMod 2) (Xq : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  G.A.transpose.mulVec Xx + Xq

/-- The X-syndrome `σx = Zx + A·Zq + C·Zz` (Eq. (58)), on `R2`, for Z errors `Zx` (X-check
qubits, `R2`), `Zq` (message qubits, `L1`), `Zz` (Z-check qubits, `L2`). -/
def sigmaX (Zx : Fin m → ZMod 2) (Zq : Fin n → ZMod 2) (Zz : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  Zx + G.A.mulVec Zq + G.C.mulVec Zz

/-- The residual Z error on the message qubits `ZRes = Zq + Bᵀ·Zz` (Eq. (61)). -/
def zRes (Zq : Fin n → ZMod 2) (Zz : Fin m → ZMod 2) : Fin n → ZMod 2 :=
  Zq + G.B.transpose.mulVec Zz

/-- Tokens of a Z-graph: `n`, `m`, then the edge lists of the three blocks, each preceded by
its length. -/
def tokens : List ℕ :=
  let ea := (List.finRange n).flatMap fun i => (List.finRange m).flatMap fun r =>
    if G.a i r then [i.val, r.val] else []
  let eb := (List.finRange n).flatMap fun j => (List.finRange m).flatMap fun ℓ =>
    if G.b j ℓ then [j.val, ℓ.val] else []
  let ed := (List.finRange m).flatMap fun ℓ => (List.finRange m).flatMap fun r =>
    if G.d ℓ r then [ℓ.val, r.val] else []
  [n, m, ea.length] ++ ea ++ [eb.length] ++ eb ++ [ed.length] ++ ed

end ZGraph

/-- **Definition 5.1 = Definition 6.1 (Lossless Z-graph).** An
`(n, m, Δ1, Δ2, η1, η2, ε1, ε2)` lossless Z-graph: a Z-graph with the degree conditions of
`ZGraph.HasDegrees` and the two expansion properties (143), (144). -/
structure LosslessZGraph (n m Δ1 Δ2 : ℕ) (η1 η2 ε1 ε2 : ℝ) extends ZGraph n m where
  /-- Degrees. -/
  degrees : toZGraph.HasDegrees Δ1 Δ2
  /-- Expansion. -/
  expands : toZGraph.Expands Δ1 Δ2 η1 η2 ε1 ε2

end LinTimeQEC


