-- Prove2me | Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder
-- name    : BPQMLDPC_Decoder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:27.955382+00:00
-- url     : https://prove2.me/theorems/55241533-f21e-5633-9a6b-dc19543945f2
-- title:
--   Tanner multigraphs, depth-$\ell$ neighbourhoods $N_\ell(i)$, $G_\ell$, $B_\ell$, $d_{\min}$ and the two-stage BPQM + erasure decoder
-- statement:
--   1. A **Tanner multigraph** (socket model, p. 19): variable nodes $[N]$, check nodes $[m]$, socket counts, and a bijection between variable and check sockets; each matched pair is an edge, parallel edges allowed. With nonzero edge coefficients $a_e$ the **parity-check matrix** is $H_{s,i}=\sum_{e\text{ joins }i,s}a_e$ (Eq. (13)) and the code is $C=\ker H$.
--   2. $d_{\min}(C)$ is the least Hamming weight of a nonzero codeword, valued in $\mathbb N\cup\{\infty\}$ with $d_{\min}(\{0\})=\infty$.
--   3. For an outgoing edge $e_i$ at variable node $i$, the depth-$\ell$ **computation graph** $N_\ell(i)$ of the message along $e_i$ (the other edges of $i$, then the other edges of each check, down to depth $\ell$): its degree tree, the Tanner-graph node at each position, and its **coefficient trajectory** $a_{\ell,i}$ (each check normalized by the coefficient of its edge toward the root). $N_\ell(i)$ **is a tree** when no variable node and no check node is reached twice (so parallel edges make it cyclic). $G_\ell=\{i:N_\ell(i)\text{ tree}\}$, $B_\ell=[N]\setminus G_\ell$ (Eq. (14)). The **number of exposed sockets** is the total degree of the distinct nodes reached.
--   4. The **success projector** $\Pi_i(c)=U_{\ell,i}^\dagger(\Pi_c\otimes I)U_{\ell,i}$ of $i$ (Eq. (15)), the depth-$\ell$ BPQM circuit of $N_\ell(i)$ acting on the qudits of its variable nodes $J_i$ and as the identity elsewhere. The output state $\rho_c=\bigotimes_jW(c_j)$.
--   5. The **decoder** (Section 4.3): stage 1 measures the coordinates of $G_\ell$ in a given order, each by its success projector (BPQM circuit, PGM, inverse circuit); stage 2 solves $H_Bc_B=-H_G\hat c_G$. For the transmitted codeword $c$ the error is
--   $$1-1\{H_{B_\ell}\text{ has full column rank}\}\cdot\operatorname{Tr}(K_c\rho_cK_c^\dagger),\qquad K_c=\Pi_{i_k}(c_{i_k})\cdots\Pi_{i_1}(c_{i_1}),$$
--   the probability that the decoder does not output $c$, counting a stage-2 system without a unique solution as an error. $P(C_N,W)$ is the maximum of this over the codewords (all values coincide by codeword independence).
--
--   **Formalization Note** An edge is identified with its variable socket. The $r$-th other socket of a node is the $r$-th socket after skipping the incoming one, in increasing order. The tensor-product embedding of an operator on $J_i$ acts as the identity on the other qudits.
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Section 4 (Eq. (13), p. 19; Eqs. (14)-(15) and the two-stage decoder, p. 20), Section 6 (p. 25-26), Appendix A.2 (p. 34)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit

/-!
# Tanner multigraphs, depth-`ℓ` neighbourhoods and the two-stage BPQM + erasure decoder

Mandal, Piveteau, Renes, Pfister, arXiv:2609.05857v2, Section 4 (Eq. (13), PDF p. 19; Eqs. (14),
(15) and the two-stage decoder, PDF p. 20), Section 6 (`P(C_N, W)`, PDF p. 25; `d_min`, `H_S`,
PDF p. 26) and Appendix A.2 (sockets of a neighbourhood, PDF p. 34).

A Tanner multigraph is given by its sockets: variable node `i` has `degV i` sockets, check node `s`
has `degC s` sockets, and a bijection matches variable sockets with check sockets; each matched pair
is an edge, identified with its variable socket. Parallel edges are allowed.
-/

noncomputable section

namespace BPQMLDPC

open Finset QaryBPQM
open scoped Kronecker Matrix

/-! ## Tanner multigraphs and their codes -/

/-- A **Tanner multigraph** in the socket model (Section 4.1, PDF p. 19; Appendix A, PDF p. 31):
variable nodes `[N]`, check nodes `[m]`, socket counts `degV`, `degC`, and a bijection between the
variable sockets and the check sockets (each matched pair is an edge). -/
structure Tanner (N m : ℕ) where
  /-- the degree (number of sockets) of every variable node -/
  degV : Fin N → ℕ
  /-- the degree (number of sockets) of every check node -/
  degC : Fin m → ℕ
  /-- the socket matching -/
  sock : (Σ i : Fin N, Fin (degV i)) ≃ (Σ s : Fin m, Fin (degC s))

/-- The edges (= variable sockets) of a Tanner multigraph. -/
abbrev Tanner.VSock {N m : ℕ} (G : Tanner N m) : Type := Σ i : Fin N, Fin (G.degV i)

/-- The **parity-check matrix** of a Tanner multigraph with nonzero edge coefficients `a`
(Eq. (13), PDF p. 19): `H_{s,i} = Σ_{e joins i and s} a_e` in `𝔽_q`. -/
def pcm {q N m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ) : Matrix (Fin m) (Fin N) (ZMod q) :=
  fun s i => ∑ e ∈ (Finset.univ.filter fun e : G.VSock => e.1 = i ∧ (G.sock e).1 = s),
    ((a e : (ZMod q)ˣ) : ZMod q)

/-- The **code** `C = {c ∈ 𝔽_q^N : Hc = 0}` of a parity-check matrix (PDF p. 19). -/
def codeOf {K : Type} [CommRing K] {m N : ℕ} (H : Matrix (Fin m) (Fin N) K) :
    Submodule K (Fin N → K) :=
  LinearMap.ker H.mulVecLin

/-- The **minimum Hamming distance** `d_min(C)` of a linear code (PDF p. 26), with values in
`ℕ∞`: the infimum of the weights of the nonzero codewords, `⊤` for the zero code (so that
`|B| < d_min({0})` holds for every `B`). -/
def dmin {K ι : Type} [CommRing K] [DecidableEq K] [Fintype ι] (C : Submodule K (ι → K)) : ℕ∞ :=
  ⨅ c ∈ C, ⨅ (_ : c ≠ 0), ((hammingNorm c : ℕ) : ℕ∞)

/-! ## Depth-`ℓ` neighbourhoods `N_ℓ(i)` -/

/-- The `r`-th element of `Fin d` other than `o`: skipping index `o`, the `d − 1` remaining sockets
of a node listed in increasing order. -/
def skipIdx {d : ℕ} (o : Fin d) (r : Fin (d - 1)) : Fin d :=
  if h : r.val < o.val then ⟨r.val, lt_trans h o.isLt⟩
  else ⟨r.val + 1, by have := r.isLt; omega⟩

/-- Descending one level of a computation graph: from the variable socket `e` (the edge on which the
variable node `e.1` sends its message), along the `r`-th other edge of `e.1` to its check node, and
from there along the `s`-th other edge of that check node to a variable socket, which is the edge on
which that child variable node sends its message upward. -/
def childSock {N m : ℕ} (G : Tanner N m) (e : G.VSock) (r : Fin (G.degV e.1 - 1))
    (s : Fin (G.degC (G.sock ⟨e.1, skipIdx e.2 r⟩).1 - 1)) : G.VSock :=
  G.sock.symm ⟨(G.sock ⟨e.1, skipIdx e.2 r⟩).1, skipIdx (G.sock ⟨e.1, skipIdx e.2 r⟩).2 s⟩

/-- The **degree tree** of the depth-`t` computation graph of the variable-to-check message along
the edge `e` (Section 4.3, PDF p. 20): the root `e.1` with its `degV − 1` other edges, every check
reached with its `degC − 1` other edges, down to depth `t`. -/
def degTree {N m : ℕ} (G : Tanner N m) : (t : ℕ) → G.VSock → DTree t
  | 0, _ => ()
  | t + 1, e => DTree.mk' (G.degV e.1) (fun r =>
      ⟨G.degC (G.sock ⟨e.1, skipIdx e.2 r⟩).1, fun s => degTree G t (childSock G e r s)⟩)

/-- The variable node of the Tanner graph at each variable position of the computation graph
`N_t` of the message along `e`. -/
def varAt {N m : ℕ} (G : Tanner N m) : (t : ℕ) → (e : G.VSock) → VPosD t (degTree G t e) → Fin N
  | 0, e, _ => e.1
  | t + 1, e, p => VPosD.cases p e.1 (fun r s p' => varAt G t (childSock G e r s) p')

/-- The check node of the Tanner graph at each check position of the computation graph `N_t` of the
message along `e`. -/
def checkAt {N m : ℕ} (G : Tanner N m) : (t : ℕ) → (e : G.VSock) → CPosD t (degTree G t e) → Fin m
  | 0, _, p => (show Empty from p).elim
  | t + 1, e, p => CPosD.cases p (fun r => (G.sock ⟨e.1, skipIdx e.2 r⟩).1)
      (fun r s p' => checkAt G t (childSock G e r s) p')

/-- The **coefficient trajectory** `a_{t,i}` of the computation graph of the message along `e`
(Section 4.3, PDF p. 20; Section 6, PDF p. 26): every check equation is normalized by the
coefficient of its edge toward the root, so the edge to child `s` of branch `r` carries the relative
coefficient `a_out⁻¹ a_s`. -/
def trajOf {q N m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ) :
    (t : ℕ) → (e : G.VSock) → TrajD q t (degTree G t e)
  | 0, _ => ()
  | t + 1, e => fun r s =>
      ((a ⟨e.1, skipIdx e.2 r⟩)⁻¹ * a (childSock G e r s), trajOf G a t (childSock G e r s))

/-- `N_t` along `e` **is a tree** (Eq. (14), PDF p. 20): no variable node and no check node of the
Tanner graph is reached twice. Edge multiplicities are inherited from the graph, so a pair of
parallel edges makes the neighbourhood cyclic. -/
def IsTreeNbhd {N m : ℕ} (G : Tanner N m) (t : ℕ) (e : G.VSock) : Prop :=
  Function.Injective (varAt G t e) ∧ Function.Injective (checkAt G t e)

/-- The **good set** `G_ℓ = {i : N_ℓ(i) is a tree}` (Eq. (14)), for the outgoing edges `out i`. -/
def goodSet {N m : ℕ} (G : Tanner N m) (ℓ : ℕ) (out : (i : Fin N) → Fin (G.degV i)) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i => IsTreeNbhd G ℓ ⟨i, out i⟩

/-- The **bad set** `B_ℓ = [N] ∖ G_ℓ` (Eq. (14)). -/
def badSet {N m : ℕ} (G : Tanner N m) (ℓ : ℕ) (out : (i : Fin N) → Fin (G.degV i)) :
    Finset (Fin N) :=
  Finset.univ \ goodSet G ℓ out

/-- The **number of sockets exposed** by the depth-`t` neighbourhood along `e` (Appendix A.2,
PDF p. 34): the total degree of the distinct variable and check nodes it reaches. -/
def exposedSockets {N m : ℕ} (G : Tanner N m) (t : ℕ) (e : G.VSock) : ℕ := by
  classical
  exact (∑ v ∈ Finset.univ.image (varAt G t e), G.degV v) +
    ∑ s ∈ Finset.univ.image (checkAt G t e), G.degC s

/-! ## The two-stage decoder (Section 4.3) -/

/-- An operator on the registers `⊗_{p ∈ P} ℂ^q` of a computation tree, placed on the channel-output
qudits `f(p)` of `⊗_{j ∈ [N]} ℂ^q` and acting as the identity on the qudits outside the range of
`f` (for injective `f`, i.e. a tree neighbourhood, this is `M ⊗ I`). -/
def embedOp {q N : ℕ} {P : Type} [Fintype P] (f : P → Fin N)
    (M : Matrix (P → ZMod q) (P → ZMod q) ℂ) : Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ := by
  classical
  exact fun x y => if ∀ j, j ∉ Set.range f → x j = y j then M (x ∘ f) (y ∘ f) else 0

/-- The **success projector** `Π_i(c) = U_{ℓ,i}†(Π_c ⊗ I)U_{ℓ,i}` (Eq. (15), PDF p. 20) of variable
node `i`, on all `N` channel-output qudits: the depth-`ℓ` BPQM circuit of `N_ℓ(i)` (degree tree and
coefficient trajectory read off the graph) acting on the qudits `J_i` of its variable nodes. -/
def succProj {q N m : ℕ} [NeZero q] (lam : ZMod q → ℝ) (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ)
    (ℓ : ℕ) (out : (i : Fin N) → Fin (G.degV i)) (i : Fin N) (c : ZMod q) :
    Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ :=
  embedOp (varAt G ℓ ⟨i, out i⟩)
    (succProjTree lam ℓ (degTree G ℓ ⟨i, out i⟩) (trajOf G a ℓ ⟨i, out i⟩) c)

/-- The **channel-output state** `ρ_c = ⊗_{j ∈ [N]} W(c_j)` of the canonical symmetric PSC with
eigen list `λ` (PDF p. 29). -/
def outState {q N : ℕ} [NeZero q] (lam : ZMod q → ℝ) (c : Fin N → ZMod q) :
    Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ :=
  piKron (fun j => pureDM (canonState lam (c j)))

/-- The **sequential stage-1 success operator** `K_c = Π_{i_k}(c_{i_k}) ⋯ Π_{i_1}(c_{i_1})`: the
coordinates `i ∈ G_ℓ` are measured in the order given by `ord` (`ord 0` first), each by its
success projector; `Tr(K_c ρ_c K_c†)` is the probability that every stage-1 estimate is correct. -/
def seqOp {q N m : ℕ} [NeZero q] (lam : ZMod q → ℝ) (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ)
    (ℓ : ℕ) (out : (i : Fin N) → Fin (G.degV i)) (ord : Equiv.Perm (Fin N)) (c : Fin N → ZMod q) :
    Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ :=
  ((List.finRange N).map fun k =>
    if ord k ∈ goodSet G ℓ out then succProj lam G a ℓ out (ord k) (c (ord k)) else 1).reverse.prod

/-- `H_{B_ℓ}` **has full column rank**: the columns of `H` indexed by the bad set are linearly
independent (stage 2 has at most one solution, Lemma 27). -/
def BadColsIndep {q N m : ℕ} (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ) (ℓ : ℕ)
    (out : (i : Fin N) → Fin (G.degV i)) : Prop :=
  LinearIndependent (ZMod q) (fun j : badSet G ℓ out => fun s => pcm G a s j)

/-- The **block-error probability for the transmitted codeword `c`** of the decoder of Section 4
(PDF pp. 20, 25): stage 1 measures the coordinates of `G_ℓ` sequentially (success projectors
`Π_i(c_i)`, adjoint circuits applied after each measurement); stage 2 solves
`H_B c_B = −H_G ĉ_G`. The decoder outputs `c` exactly when every stage-1 estimate is correct and
`H_B` has full column rank; otherwise (a wrong estimate, or a stage-2 system without a unique
solution) it is counted as a block error. So the error is `1 − 1{H_B full rank} Tr(K_c ρ_c K_c†)`. -/
def decErr {q N m : ℕ} [NeZero q] (lam : ZMod q → ℝ) (G : Tanner N m) (a : G.VSock → (ZMod q)ˣ)
    (ℓ : ℕ) (out : (i : Fin N) → Fin (G.degV i)) (ord : Equiv.Perm (Fin N)) (c : Fin N → ZMod q) :
    ℝ := by
  classical
  exact 1 - (if BadColsIndep G a ℓ out then 1 else 0) *
    (seqOp lam G a ℓ out ord c * outState lam c * (seqOp lam G a ℓ out ord c)ᴴ).trace.re

/-- The **conditional block-error probability** `P(C_N, W)` of a realized code (PDF p. 25), taken as
the maximum over transmitted codewords `c ∈ C_N` of `decErr` (a finite nonempty maximum; by the
codeword independence of Section 4.4 all values coincide). -/
def condBlockErr {q N m : ℕ} [NeZero q] (lam : ZMod q → ℝ) (G : Tanner N m)
    (a : G.VSock → (ZMod q)ˣ) (ℓ : ℕ) (out : (i : Fin N) → Fin (G.degV i))
    (ord : Equiv.Perm (Fin N)) : ℝ :=
  ⨆ c : codeOf (pcm G a), decErr lam G a ℓ out ord c

end BPQMLDPC


