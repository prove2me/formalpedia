-- Prove2me | Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
-- name    : BPQMLDPC_Trees
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:17.155721+00:00
-- url     : https://prove2.me/theorems/52e4380f-224a-5fad-8216-6be92b81fe5d
-- title:
--   Degree trees, coefficient trajectories $A_t$, tree channels $W_t^{a}$, $F_t$, $P_t$, $\mathrm{Reg}_{\rm BPQM}(d_v,d_c)$ and their irregular versions
-- statement:
--   1. A **degree tree** of depth $t$ records the shape of a variable-to-check computation tree: depth $0$ is a leaf; depth $t+1$ is a root degree $i$ with, for each of its $i-1$ incoming branches, a check degree $j$ and $j-1$ depth-$t$ degree trees. The $(d_v,d_c)$-regular tree has all variable degrees $d_v$ and all check degrees $d_c$.
--   2. **Coefficient trajectories** (Definition 20): for each check of the tree and each incoming edge, a relative coefficient $a_{\rm out}^{-1}a_s\in[q]\setminus\{0\}$, recursively; on the regular tree this is $A_0=\{\emptyset\}$, $A_{t+1}=(((([q]\setminus\{0\})\times A_t)^{d_c-1})^{d_v-1}$. Averages over trajectories are uniform.
--   3. The **tree channel** (Section 3.4): $W_0=W$; the $r$-th check-to-variable channel is
--   $$W^{\boxplus}_{t+1,r}(c)=q^{-(j-2)}\sum_{u:\,c+\sum_su_s=0}\bigotimes_s\big(W_t^{a^{(r,s)}}\big)^{(a_{t+1,r,s})}(u_s),$$
--   and $W_{t+1}=W\circledast W^{\boxplus}_{t+1,0}\circledast\cdots$. On the regular tree this is $W_t^{a_t}$.
--   4. $F_t(W)=\mathbb E_{A_t}F(W_t^{A_t})$ and $P_t(W)=\mathbb E_{A_t}P_{\rm err}(W_t^{A_t})$ with $P_{\rm err}$ the optimal error; $\mathrm{Reg}_{\rm BPQM}(d_v,d_c)$ is the set of symmetric $q$-ary PSCs with $F_t\to0$ and $P_t\to0$ (Eq. (12)).
--   5. **Irregular** (Appendix A): for finitely supported degree distributions, the probability of a degree tree (root degree $\sim\rho$, check degrees $\sim\gamma$, other variable degrees $\sim\eta$), $F_{\gamma,\eta}(W_t)$, $P_{\gamma,\eta,t}(W)$, the check-half-iteration fidelity $F_{\gamma,\eta}(W_t^{\boxplus})$, the root-perspective error $P^{L,\gamma,\eta}_{\rm err}(W_t)$ (root degree $\sim L$), and $\mathrm{Reg}_{\rm BPQM}(\gamma,\eta)$.
--   6. Degree distributions: nonnegative, finitely supported, summing to one, no mass at degree $0$; $L'(1)=\sum_iiL_i$; the edge perspective $\eta_i=iL_i/L'(1)$; the polynomial $\eta(x)=\sum_i\eta_ix^{i-1}$; $d_\eta=\min\{i:\eta_i>0\}$.
--
--   **Formalization Note** The output space of $W_t$ grows with $t$: it is a type computed recursively from the degree tree (the root's output times the outputs of all descendant subtrees). Trajectory coefficients are units of `ZMod q`. A tree expectation is a finite sum over degree trees whose degrees are bounded by the largest degree in the supports; trees with other degrees have probability zero. At a check of degree one (allowed only in the irregular tree averages) the formula gives the operator $q\cdot1\{c=0\}$, which records the exact knowledge $c=0$; it has fidelity $0$ and error $0$, as the paper's bounds $\gamma_1(1+(q-1)F)^0$ require.
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Definition 20, Section 3.4, Eq. (12), pp. 17-18; Appendix A.1-A.2, pp. 31-35

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

/-!
# Computation trees, coefficient trajectories, tree channels and density evolution

Mandal, Piveteau, Renes, Pfister, arXiv:2609.05857v2, Section 3.4 (Definition 20, the channels
`W_t^{a_t}`, `F_t`, `P_t`, Eq. (12), PDF pp. 17–18) and Appendix A.1–A.2 (degree trees `D_t`,
`D^r_t`, `W_t(D, a)`, `F_{γ,η}`, `P_{γ,η,t}`, `Reg_BPQM(γ, η)`, `P^{L,γ,η}_err`, PDF pp. 31–35).

A **degree tree** of depth `t` records the shape of a depth-`t` variable-to-check computation tree:
the degree `i` of its root variable node, which has `i − 1` incoming check branches, and for each
branch the degree `j` of the check node and the `j − 1` depth-`(t−1)` degree trees of its incoming
variable children. The `(d_v, d_c)`-regular computation tree of Section 3.4 is the degree tree
`constTree dv dc t` in which every variable node has degree `d_v` and every check node degree
`d_c`; the coefficient trajectories `A_t` of Definition 20 are the trajectories of that tree.
-/

noncomputable section

namespace BPQMLDPC

open Finset QaryBPQM
open scoped Kronecker Matrix

/-! ## Degree trees -/

/-- **Degree trees** of depth `t` (Section 3.4, PDF p. 17; Appendix A.1, PDF p. 32): `DTree 0` has
one element (a leaf variable node); an element of `DTree (t+1)` is a pair `⟨i, br⟩` of a root
variable-node degree `i` and, for each of its `i − 1` incoming branches `r`, a check branch
(`CBranch t`): a check-node degree `j` and `j − 1` incoming depth-`t` degree trees. -/
def DTree : ℕ → Type
  | 0 => Unit
  | t + 1 => Σ i : ℕ, Fin (i - 1) → Σ j : ℕ, Fin (j - 1) → DTree t

/-- A **check branch** of depth `t`: a check-node degree `j` and the `j − 1` depth-`t` degree trees
of the variable nodes feeding it. -/
abbrev CBranch (t : ℕ) : Type := Σ j : ℕ, Fin (j - 1) → DTree t

/-- Build a depth-`(t+1)` degree tree from its root degree `i` and its `i − 1` check branches. -/
def DTree.mk' {t : ℕ} (i : ℕ) (br : Fin (i - 1) → CBranch t) : DTree (t + 1) :=
  (⟨i, br⟩ : Σ i : ℕ, Fin (i - 1) → CBranch t)

/-- The root variable-node degree of a depth-`(t+1)` degree tree. -/
def DTree.vdeg {t : ℕ} (D : DTree (t + 1)) : ℕ :=
  (show Σ i : ℕ, Fin (i - 1) → CBranch t from D).1

/-- The `r`-th incoming check branch of a depth-`(t+1)` degree tree. -/
def DTree.br {t : ℕ} (D : DTree (t + 1)) : Fin (D.vdeg - 1) → CBranch t :=
  (show Σ i : ℕ, Fin (i - 1) → CBranch t from D).2

/-- The `(d_v, d_c)`-**regular** degree tree of depth `t` (Section 3.4, PDF p. 17): every variable
node has degree `d_v` (hence `d_v − 1` incoming check branches) and every check node degree `d_c`
(hence `d_c − 1` incoming variable children). -/
def constTree (dv dc : ℕ) : (t : ℕ) → DTree t
  | 0 => ()
  | t + 1 => DTree.mk' dv (fun _ => ⟨dc, fun _ => constTree dv dc t⟩)

/-! ## Coefficient trajectories (Definition 20) -/

/-- **Coefficient trajectories** on a degree tree (Definition 20, PDF p. 17; Appendix A.1): at depth
`0` the unique empty trajectory; at depth `t+1`, for every incoming branch `r` of the root and every
incoming edge `s` of its check node, the relative coefficient `a_{t+1,r,s} = a_out⁻¹ a_s`, a nonzero
element of `𝔽_q` (encoded as a unit of `ZMod q`), together with the trajectory `a^{(r,s)}_t` of the
descendant subtree. On `constTree dv dc t` this is `A_t`:
`A_{t+1} = (((([q]∖{0}) × A_t)^{d_c−1})^{d_v−1}`. -/
def TrajD (q : ℕ) : (t : ℕ) → DTree t → Type
  | 0, _ => Unit
  | t + 1, D => (r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) →
      (ZMod q)ˣ × TrajD q t ((D.br r).2 s)

/-- The trajectories of a check branch: for every incoming edge `s`, its relative coefficient and
the trajectory of the descendant subtree. -/
abbrev CTraj (q : ℕ) (t : ℕ) (b : CBranch t) : Type :=
  (s : Fin (b.1 - 1)) → (ZMod q)ˣ × TrajD q t (b.2 s)

instance instFintypeTrajD (q : ℕ) [NeZero q] : (t : ℕ) → (D : DTree t) → Fintype (TrajD q t D)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | t + 1, D => by
      haveI : ∀ D' : DTree t, Fintype (TrajD q t D') := instFintypeTrajD q t
      exact inferInstanceAs (Fintype ((r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) →
        (ZMod q)ˣ × TrajD q t ((D.br r).2 s)))

/-- The **regular coefficient-trajectory set** `A_t` of Definition 20 (PDF p. 17). -/
abbrev RegTraj (q dv dc t : ℕ) : Type := TrajD q t (constTree dv dc t)

/-- The uniform average `E_{A|D}[φ(A)]` over the coefficient trajectories of a degree tree
(PDF pp. 17–18, 32: the relative coefficients are independent and uniform on `[q]∖{0}`, so the
trajectory is uniform on `TrajD q t D`). -/
def trajAvg (q : ℕ) [NeZero q] (t : ℕ) (D : DTree t) (φ : TrajD q t D → ℝ) : ℝ :=
  (Fintype.card (TrajD q t D) : ℝ)⁻¹ * ∑ a : TrajD q t D, φ a

/-! ## Tree channels `W_t^{a}` and `W_t(D, a)` -/

/-- Output index of the tree channel on a degree tree: the root's physical output `ι` and, for each
branch `r` and child `s`, the output of the child's subtree (Section 3.4: "the tensor product
combines the channel outputs from the disjoint descendant subtrees"). -/
def TOutD (ι : Type) : (t : ℕ) → DTree t → Type
  | 0, _ => ι
  | t + 1, D => ι × ((r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) →
      TOutD ι t ((D.br r).2 s))

/-- Output index of a check-to-variable message on a check branch. -/
abbrev COut (ι : Type) (t : ℕ) (b : CBranch t) : Type :=
  (s : Fin (b.1 - 1)) → TOutD ι t (b.2 s)

instance instFintypeTOutD (ι : Type) [Fintype ι] [DecidableEq ι] :
    (t : ℕ) → (D : DTree t) → Fintype (TOutD ι t D)
  | 0, _ => inferInstanceAs (Fintype ι)
  | t + 1, D => by
      haveI : ∀ D' : DTree t, Fintype (TOutD ι t D') := instFintypeTOutD ι t
      exact inferInstanceAs (Fintype (ι × ((r : Fin (D.vdeg - 1)) →
        (s : Fin ((D.br r).1 - 1)) → TOutD ι t ((D.br r).2 s))))

instance instDecEqTOutD (ι : Type) [Fintype ι] [DecidableEq ι] :
    (t : ℕ) → (D : DTree t) → DecidableEq (TOutD ι t D)
  | 0, _ => inferInstanceAs (DecidableEq ι)
  | t + 1, D => by
      haveI : ∀ D' : DTree t, DecidableEq (TOutD ι t D') := instDecEqTOutD ι t
      haveI : ∀ D' : DTree t, Fintype (TOutD ι t D') := instFintypeTOutD ι t
      exact inferInstanceAs (DecidableEq (ι × ((r : Fin (D.vdeg - 1)) →
        (s : Fin ((D.br r).1 - 1)) → TOutD ι t ((D.br r).2 s))))

/-- The **normalized check-node combination** of Section 3.4 (PDF p. 18): for `j − 1` incoming
channels `V_s` with relative coefficients `a_s`,
`W^⊞(c) = q^{−(j−2)} Σ_{u : c + Σ_s u_s = 0} ⊗_s V_s^{(a_s)}(u_s)`, where `V^{(a)}` is the
multiplication channel (Definition 13) and `u_s = a_s c_s`; i.e. the uniform average over the
`q^{j−2}` tuples satisfying the normalized parity check `c + Σ_s a_s c_s = 0`. The power `q^{j−2}`
is an integer power (`j ≥ 1`). -/
def normCheck {q : ℕ} [NeZero q] (j : ℕ) {κ : Fin (j - 1) → Type} [∀ s, Fintype (κ s)]
    (a : Fin (j - 1) → ZMod q) (V : (s : Fin (j - 1)) → ZMod q → Matrix (κ s) (κ s) ℂ) :
    ZMod q → Matrix ((s : Fin (j - 1)) → κ s) ((s : Fin (j - 1)) → κ s) ℂ :=
  fun c => ((q : ℂ) ^ ((j : ℤ) - 2))⁻¹ •
    ∑ u ∈ (Finset.univ.filter fun u : Fin (j - 1) → ZMod q => c + ∑ s, u s = 0),
      piKron (fun s => mulChan (V s) (a s) (u s))

/-- The **exact tree channel** `W_t(D, a)` of the depth-`t` computation tree with degree tree `D`
and coefficient trajectory `a` (Section 3.4, PDF p. 18; Appendix A.1, PDF p. 32), for the physical
CQ channel `W`: `W_0 := W` and
`W_{t+1}(D, a)(c) = W(c) ⊗ ⊗_r W^⊞_{t+1,r}(c)` with `W^⊞_{t+1,r}` the normalized check-node
combination (`normCheck`) of the depth-`t` subtree channels `W_t((D.br r).2 s, a^{(r,s)})` with the
relative coefficients `a_{t+1,r,s}`. This is `W ⊛ W^⊞_{t+1,0} ⊛ ⋯ ⊛ W^⊞_{t+1,d_v−2}` (bit-node
combining, Definition 12) with the tensor factors in this order. On `constTree dv dc t` it is the
channel `W_t^{a_t}` of Section 3.4. -/
def treeChan {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) : (t : ℕ) → (D : DTree t) → TrajD q t D →
    ZMod q → Matrix (TOutD ι t D) (TOutD ι t D) ℂ
  | 0, _, _ => W
  | t + 1, D, a => fun c =>
      W c ⊗ₖ piKron (fun r : Fin (D.vdeg - 1) =>
        normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan W t ((D.br r).2 s) (a r s).2) c)

/-- The **check-to-variable channel** `W_t^⊞` on a check branch `b` with trajectory `a`
(Appendix A.1, PDF p. 32): the normalized check-node combination of the incoming depth-`t` tree
channels. -/
def checkChan {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) (t : ℕ) (b : CBranch t) (a : CTraj q t b) :
    ZMod q → Matrix (COut ι t b) (COut ι t b) ℂ :=
  normCheck b.1 (fun s => (((a s).1 : (ZMod q)ˣ) : ZMod q)) (fun s => treeChan W t (b.2 s) (a s).2)

/-! ## Regular density evolution (Section 3.4) -/

/-- The **average fidelity** `F_t(W) = E_{A_t}[F(W_t^{A_t})]` on the `(d_v, d_c)`-regular tree
(PDF p. 18), `A_t` uniform on `A_t`, for the physical channel `W : u ↦ |ψ_u⟩⟨ψ_u|`. -/
def regFid {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (dv dc : ℕ)
    (ψ : ZMod q → EuclideanSpace ℂ ι) (t : ℕ) : ℝ :=
  trajAvg q t (constTree dv dc t) (fun a => chanFid (treeChan (pureChan ψ) t _ a))

/-- The **average symbol-error probability** `P_t(W) = E_{A_t}[Perr(W_t^{A_t})]` on the
`(d_v, d_c)`-regular tree (PDF p. 18), `Perr` the optimal uniform-prior error (Lemma 18). -/
def regErr {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (dv dc : ℕ)
    (ψ : ZMod q → EuclideanSpace ℂ ι) (t : ℕ) : ℝ :=
  trajAvg q t (constTree dv dc t) (fun a => optErr (treeChan (pureChan ψ) t _ a))

/-- The **BPQM success region** `Reg_BPQM(d_v, d_c)` (Eq. (12), PDF p. 18): `W` is a symmetric
q-ary PSC with `lim_t F_t(W) = 0` and `lim_t P_t(W) = 0`. -/
def RegBPQM {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (dv dc : ℕ)
    (ψ : ZMod q → EuclideanSpace ℂ ι) : Prop :=
  IsSymPSC ψ ∧ Filter.Tendsto (regFid dv dc ψ) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (regErr dv dc ψ) Filter.atTop (nhds 0)

/-! ## Irregular density evolution (Appendix A) -/

/-- A bound on all degrees in the supports of three finite-support distributions. -/
def degBound (ρ η γ : ℕ →₀ ℝ) : ℕ :=
  (ρ.support ∪ η.support ∪ γ.support).sup id

/-- All degree trees of depth `t` whose node degrees are at most `K` (a finite set). -/
def treesUpTo (K : ℕ) : (t : ℕ) → Finset (DTree t)
  | 0 => {()}
  | t + 1 => ((Finset.range (K + 1)).sigma fun i =>
      Fintype.piFinset fun _ : Fin (i - 1) =>
        (Finset.range (K + 1)).sigma fun j =>
          Fintype.piFinset fun _ : Fin (j - 1) => treesUpTo K t :
      Finset (Σ i : ℕ, Fin (i - 1) → CBranch t))

/-- All check branches of depth `t` with degrees at most `K`. -/
def branchesUpTo (K t : ℕ) : Finset (CBranch t) :=
  (Finset.range (K + 1)).sigma fun j => Fintype.piFinset fun _ : Fin (j - 1) => treesUpTo K t

/-- The **probability of a degree tree** (Appendix A.1, A.2, PDF pp. 32–33): the root variable node
has degree `i` with probability `ρ_i`; every check node has degree `j` with probability `γ_j`; every
non-root variable node has degree `i` with probability `η_i`; all degrees independent. `ρ = η` gives
the edge-perspective tree `D_t`, `ρ = L` the root-perspective tree `D^r_t`. -/
def treeWt (η γ : ℕ → ℝ) : (t : ℕ) → (ℕ → ℝ) → DTree t → ℝ
  | 0, _, _ => 1
  | t + 1, ρ, D => ρ D.vdeg *
      ∏ r : Fin (D.vdeg - 1), (γ (D.br r).1 * ∏ s, treeWt η γ t η ((D.br r).2 s))

/-- The probability of a check branch of depth `t`: check degree `j` with probability `γ_j`, the
`j − 1` incoming edge-perspective trees independent. -/
def branchWt (η γ : ℕ → ℝ) (t : ℕ) (b : CBranch t) : ℝ :=
  γ b.1 * ∏ s, treeWt η γ t η (b.2 s)

/-- `E_{D}[E_{A|D}[φ(D, A)]]` over the depth-`t` degree tree with root distribution `ρ`, variable
distribution `η`, check distribution `γ` and uniform trajectories. -/
def treeExp (q : ℕ) [NeZero q] (ρ η γ : ℕ →₀ ℝ) (t : ℕ)
    (φ : (D : DTree t) → TrajD q t D → ℝ) : ℝ :=
  ∑ D ∈ treesUpTo (degBound ρ η γ) t, treeWt η γ t ρ D * trajAvg q t D (φ D)

/-- The **irregular average fidelity** `F_{γ,η}(W_t) = E_{D_t} E_{A_t|D_t}[F(W_t(D_t, A_t))]`
(Appendix A.1, PDF p. 32), `D_t` the edge-perspective degree tree (root degree `∼ η`). -/
def irrFid {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (η γ : ℕ →₀ ℝ)
    (ψ : ZMod q → EuclideanSpace ℂ ι) (t : ℕ) : ℝ :=
  treeExp q η η γ t (fun D a => chanFid (treeChan (pureChan ψ) t D a))

/-- The **irregular average symbol-error probability**
`P_{γ,η,t}(W) = E_{D_t} E_{A_t|D_t}[Perr(W_t(D_t, A_t))]` (Appendix A.1, PDF p. 32). -/
def irrErr {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (η γ : ℕ →₀ ℝ)
    (ψ : ZMod q → EuclideanSpace ℂ ι) (t : ℕ) : ℝ :=
  treeExp q η η γ t (fun D a => optErr (treeChan (pureChan ψ) t D a))

/-- The **average fidelity of the check-to-variable channel** `F_{γ,η}(W_t^⊞)` after the check-node
half-iteration at level `t` (Appendix A.1, PDF p. 32): check degree `j ∼ γ`, the `j − 1` incoming
depth-`t` edge-perspective trees independent, trajectories uniform. -/
def irrCheckFid {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (η γ : ℕ →₀ ℝ)
    (ψ : ZMod q → EuclideanSpace ℂ ι) (t : ℕ) : ℝ :=
  ∑ b ∈ branchesUpTo (degBound η η γ) t, branchWt η γ t b *
    ((Fintype.card (CTraj q t b) : ℝ)⁻¹ *
      ∑ a : CTraj q t b, chanFid (checkChan (pureChan ψ) t b a))

/-- The **root-perspective average error** `P^{L,γ,η}_err(W_t) = E_{D^r_t} E_{A^r_t|D^r_t}[Perr(W_t(D^r_t, A^r_t))]`
(Appendix A.2, PDF p. 35): root degree `∼ L` (the fixed outgoing edge excluded, so `i − 1`
incoming branches), deeper degrees `∼ η, γ`. -/
def rootErr {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (L η γ : ℕ →₀ ℝ)
    (ψ : ZMod q → EuclideanSpace ℂ ι) (t : ℕ) : ℝ :=
  treeExp q L η γ t (fun D a => optErr (treeChan (pureChan ψ) t D a))

/-- The **irregular BPQM success region** `Reg_BPQM(γ, η)` (Appendix A.1, PDF p. 33): `W` is a
symmetric q-ary PSC with `lim_t F_{γ,η}(W_t) = 0` and `lim_t P_{γ,η,t}(W) = 0`. -/
def RegBPQMIrr {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] (η γ : ℕ →₀ ℝ)
    (ψ : ZMod q → EuclideanSpace ℂ ι) : Prop :=
  IsSymPSC ψ ∧ Filter.Tendsto (irrFid η γ ψ) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (irrErr η γ ψ) Filter.atTop (nhds 0)

/-- A **finite-support degree distribution**: nonnegative, summing to one, no mass on degree `0`
(`L(x) = Σ_{i ≥ 1} L_i x^i`, PDF p. 31). -/
def IsDegDist (f : ℕ →₀ ℝ) : Prop :=
  (∀ i, 0 ≤ f i) ∧ f.sum (fun _ v => v) = 1 ∧ f 0 = 0

/-- `L′(1) = Σ_i i L_i` (PDF p. 31). -/
def dist'1 (f : ℕ →₀ ℝ) : ℝ :=
  f.sum fun i v => (i : ℝ) * v

/-- The **edge-perspective distribution** `η_i = i L_i / L′(1)` of a node-perspective distribution
`L` (PDF p. 31); likewise `γ_j = j P_j / P′(1)`. -/
def edgeDist (f : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  Finsupp.ofSupportFinite (fun i => (i : ℝ) * f i / dist'1 f)
    (Set.Finite.subset f.support.finite_toSet (by
      intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h
      apply hi
      simp [h]))

/-- The generating polynomial `η(x) = Σ_i η_i x^{i−1}` of an edge-perspective distribution
(PDF p. 31). -/
def genPoly (f : ℕ →₀ ℝ) (x : ℝ) : ℝ :=
  f.sum fun i v => v * x ^ (i - 1)

/-- `d_η := min{i : η_i > 0}` (Theorem 32, PDF p. 33). -/
def minDeg (f : ℕ →₀ ℝ) : ℕ :=
  sInf {i : ℕ | 0 < f i}

end BPQMLDPC


