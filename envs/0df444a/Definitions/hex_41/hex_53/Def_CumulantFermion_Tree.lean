-- Prove2me | Definitions.hex_41.hex_53.Def_CumulantFermion_Tree
-- name    : CumulantFermion_Tree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:16.41643+00:00
-- url     : https://prove2.me/theorems/4153314b-798a-5ce0-a7c6-fd250151939f
-- title:
--   Labelled trees, growing paths, $b_i$, $p_{T,\omega}$, $a(\omega,t)$, assignments $\chi\in\mathcal A(T)$, propagators (19), signed minors, $h_\tau$, tree terms of (17) (corrected)
-- statement:
--   Labelled trees on $[s]$ are trees $T$ on `Fin s`; edges are pairs $(i,j)$ with $i<j$. A growing path is an ordering $\omega$ of the vertices with $\omega(1)=0$ (the root, the minimum) in which every later vertex is adjacent to an earlier one. $X_i=\{\omega(1),..,\omega(i)\}$; a pair crosses $X$ if exactly one endpoint lies in $X$; $b_i$ counts the tree edges crossing $X_i$; $p_{T,\omega}(t)=\prod_{i\le s-1}t_i^{b_i-1}$; $a(\omega,t)_{jj}=1$ and $a(\omega,t)_{jk}=\prod_{i:(j,k)\text{ crosses }X_i}t_i$. An assignment gives each edge $(i,j)$ a triple $(\sigma,k,l)$ ($\sigma=+1$: $P_j^-(l)\to P_i^+(k)$; $\sigma=-1$: $P_i^-(k)\to P_j^+(l)$); it is valid ($\chi\in\mathcal A(T)$) when no operator is used twice; the propagator is $g_{\tau_i-\tau_j}(P_i^-(k),P_j^+(l))$ or $g_{\tau_j-\tau_i}(P_j^-(l),P_i^+(k))$ (19). For a square matrix $W$ and contracted rows $a_e$, columns $b_e$, the signed minor is $\sum_{\sigma:\sigma(a_e)=b_e}\mathrm{sgn}\,\sigma\prod_{x\notin a}W_{x\sigma(x)}$, i.e. $\det W_{\hat a,\hat b}$ times its Laplace sign $(-1)^{\sum(a_e+b_e)}\mathrm{sgn}\,\pi$. $h_\tau(T,\chi)=\sum_{\omega}\int_{[0,1]^{s-1}}p_{T,\omega}(t)\,D\,dt$ with $D$ the signed minor of $[a(\omega,t)_{ij}\hat G]$ at the slots contracted by $\chi$; the tree term is $\sum_{\chi\in\mathcal A(T)}\big(\prod_i(-1)^{m_{P_i}(m_{P_i}+1)/2}\big)\prod_{(i,j)\in T}g_{\tau_i,\tau_j}(P_i,P_j,\chi_{ij})\,h_\tau(T,\chi)$.
--
--   **Formalization Note** These are the objects of Theorem 4.4 in the corrected convention established there (diagonal blocks $G_{0^-}$, sign $(-1)^{m(m+1)/2}$ per term, Laplace sign including the pairing permutation); the source's $\alpha_{T,\chi}$ is not used. "Adjacent to an earlier vertex" is equivalent to "the parent appeared earlier" for trees.
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Section 3.1, Eq. (17)–(21), pp. 17–19; Section 4.1.1, Eq. (44)–(45), pp. 35–36; Theorem 4.4, p. 43

import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-! ## Labelled trees, growing paths and interpolation weights (Sections 3.1 and 4.1.1) -/

/-- The labelled trees `𝒯([s])` on the vertex set `[s]` (0-based: `Fin s`)
(arXiv:2512.12010v2, p. 17). -/
def TreeOn (s : ℕ) : Type := {T : SimpleGraph (Fin s) // T.IsTree}

noncomputable instance (s : ℕ) : Fintype (TreeOn s) := by
  unfold TreeOn; exact Fintype.ofFinite _

/-- The edges `(i, j) ∈ T` of a graph on `Fin s`, written with `i < j` (arXiv:2512.12010v2, p. 17). -/
def TEdge {s : ℕ} (T : SimpleGraph (Fin s)) : Type := {e : Fin s × Fin s // e.1 < e.2 ∧ T.Adj e.1 e.2}

noncomputable instance {s : ℕ} (T : SimpleGraph (Fin s)) : Fintype (TEdge T) := by
  unfold TEdge; exact Fintype.ofFinite _

instance {s : ℕ} (T : SimpleGraph (Fin s)) : DecidableEq (TEdge T) := by
  unfold TEdge; infer_instance

/-- A pair of vertices `(j, k)` *crosses* the set `X` (`ℓ ∼ ∂X`): exactly one of `j, k` lies in `X`
(arXiv:2512.12010v2, p. 19, p. 35). -/
def Crosses {s : ℕ} (X : Finset (Fin s)) (j k : Fin s) : Prop :=
  (j ∈ X ∧ k ∉ X) ∨ (j ∉ X ∧ k ∈ X)

instance {s : ℕ} (X : Finset (Fin s)) (j k : Fin s) : Decidable (Crosses X j k) := by
  unfold Crosses; infer_instance

/-- A growing path of a tree `T` on `Fin s`, rooted at the minimum `0`: an ordering `ω` of the vertices
(`ω k` is the paper's `ω(k+1)`) with `ω(1) = 0` in which every later vertex is adjacent to an earlier
one, i.e. its parent (towards the root) has already appeared
(arXiv:2512.12010v2, p. 19 and p. 35). **Formalization Note.** For a tree, "adjacent to an earlier
vertex" is equivalent to "its parent appeared earlier", since every prefix is then connected and
contains the root. -/
def IsGrowingPath {s : ℕ} (T : SimpleGraph (Fin s)) (ω : Equiv.Perm (Fin s)) : Prop :=
  (∀ k : Fin s, k.val = 0 → (ω k).val = 0) ∧
    ∀ k : Fin s, k.val ≠ 0 → ∃ k' : Fin s, k' < k ∧ T.Adj (ω k') (ω k)

/-- The visited set `X_i = {ω(1), …, ω(i)}` after `i` steps of the ordering `ω`
(arXiv:2512.12010v2, p. 19). -/
def prefixSet {s : ℕ} (ω : Equiv.Perm (Fin s)) (i : ℕ) : Finset (Fin s) :=
  (Finset.univ.filter (fun k : Fin s => k.val < i)).image ω

/-- `b_i`: the number of edges of `T` crossing `X_i` (arXiv:2512.12010v2, p. 19, p. 36, Proposition 1). -/
def bcount {s : ℕ} (T : SimpleGraph (Fin s)) (ω : Equiv.Perm (Fin s)) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun e : TEdge T => Crosses (prefixSet ω i) e.1.1 e.1.2)).card

/-- The path weight `p_{T,ω}(t) = t_1^{b_1−1} ⋯ t_{s−1}^{b_{s−1}−1}` on `[0,1]^{s−1}`; the coordinate
`t q`, `q : Fin (s−1)`, is the paper's `t_{q+1}` (arXiv:2512.12010v2, p. 19, p. 36). -/
def pTw {s : ℕ} (T : SimpleGraph (Fin s)) (ω : Equiv.Perm (Fin s)) (t : Fin (s - 1) → ℝ) : ℝ :=
  ∏ q : Fin (s - 1), t q ^ (bcount T ω (q.val + 1) - 1)

/-- The interpolation weights `a(ω, t)_{jk} = Π_{1 ≤ i ≤ s−1, (j,k) crosses X_i} t_i` for `j ≠ k` and
`a(ω, t)_{jj} = 1` (arXiv:2512.12010v2, Eq. (21), p. 19; Eq. (44)–(45), p. 36). -/
def aW {s : ℕ} (ω : Equiv.Perm (Fin s)) (t : Fin (s - 1) → ℝ) (j k : Fin s) : ℝ :=
  if j = k then 1
  else ∏ q : Fin (s - 1), if Crosses (prefixSet ω (q.val + 1)) j k then t q else 1

/-! ## Contraction assignments (Section 3.1, p. 18) -/

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- A choice `χ` of one contraction `χ_ij = (σ, k, l)` for every edge `(i, j) ∈ T`, `i < j`
(arXiv:2512.12010v2, p. 18). The sign is a Boolean: `true` is `σ = +1` (the contraction runs from
`P_j⁻(l)` to `P_i⁺(k)`), `false` is `σ = −1` (from `P_i⁻(k)` to `P_j⁺(l)`). -/
def Assign {s : ℕ} (Q : Fin s → Term Ω) (T : SimpleGraph (Fin s)) : Type :=
  (e : TEdge T) → Bool × Fin (Q e.1.1).m × Fin (Q e.1.2).m

noncomputable instance {s : ℕ} (Q : Fin s → Term Ω) (T : SimpleGraph (Fin s)) :
    Fintype (Assign Q T) := by
  unfold Assign; exact Fintype.ofFinite _

/-- The annihilation operator used by the contraction on the edge `e = (i, j)`: `P_i⁻(k)` if
`σ = −1`, `P_j⁻(l)` if `σ = +1`, as a slot (row of (11)). -/
def annSlot {s : ℕ} {Q : Fin s → Term Ω} {T : SimpleGraph (Fin s)} (χ : Assign Q T) (e : TEdge T) :
    Slot Q :=
  if (χ e).1 then ⟨e.1.2, (χ e).2.2⟩ else ⟨e.1.1, (χ e).2.1⟩

/-- The creation operator used by the contraction on the edge `e = (i, j)`: `P_j⁺(l)` if `σ = −1`,
`P_i⁺(k)` if `σ = +1`, as a slot (column of (11)). -/
def creSlot {s : ℕ} {Q : Fin s → Term Ω} {T : SimpleGraph (Fin s)} (χ : Assign Q T) (e : TEdge T) :
    Slot Q :=
  if (χ e).1 then ⟨e.1.1, (χ e).2.1⟩ else ⟨e.1.2, (χ e).2.2⟩

/-- `χ ∈ 𝒜(T)`: every creation or annihilation operator `P_i^±(k)` is selected at most once
(arXiv:2512.12010v2, p. 18). -/
def IsValidAssign {s : ℕ} {Q : Fin s → Term Ω} {T : SimpleGraph (Fin s)} (χ : Assign Q T) : Prop :=
  Function.Injective (annSlot χ) ∧ Function.Injective (creSlot χ)

/-- The propagator `g_{τ_i,τ_j}(P_i, P_j, χ_ij)` of Eq. (19): `g_{τ_i−τ_j}(P_i⁻(k), P_j⁺(l))` if
`χ_ij = (−1, k, l)` and `g_{τ_j−τ_i}(P_j⁻(l), P_i⁺(k))` if `χ_ij = (+1, k, l)`
(arXiv:2512.12010v2, Eq. (19), p. 18). -/
def propag (β : ℝ) (h : Matrix Ω Ω ℂ) {s : ℕ} (Q : Fin s → Term Ω) (τ : Fin s → ℝ)
    {T : SimpleGraph (Fin s)} (χ : Assign Q T) (e : TEdge T) : ℂ :=
  if (χ e).1 then green β h (τ e.1.2 - τ e.1.1) ((Q e.1.2).minus (χ e).2.2) ((Q e.1.1).plus (χ e).2.1)
  else green β h (τ e.1.1 - τ e.1.2) ((Q e.1.1).minus (χ e).2.1) ((Q e.1.2).plus (χ e).2.2)

/-! ## The remainder determinant (corrected form) -/

open Classical in
/-- The signed minor of a square matrix `W` left after the rows `a e` and the columns `b e` are
contracted pairwise (`a e ↔ b e`):
`Σ_{σ ∈ Sym(ι), σ(a e) = b e ∀ e} sgn σ · Π_{x ∉ range a} W_{x, σ x}`.
It is the coefficient of `Π_e W_{a e, b e}` in `det W`, i.e. the minor `det W_{â, b̂}` (rows `a`,
columns `b` deleted, remaining order kept) times the sign `(−1)^{Σ_e (a_e + b_e)} · sgn(π)` of the
generalized Laplace expansion, where `π` matches the sorted rows to the sorted columns along the pairs.
It is the Grassmann integral (66) with the correct sign. -/
def signedMinor {ι κ : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ) (a b : κ → ι) : ℂ :=
  ∑ σ : Equiv.Perm ι,
    if ∀ e, σ (a e) = b e then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ x ∈ Finset.univ.filter (fun x => x ∉ Set.range a), W x (σ x)
    else 0

/-- The weighted corrected Wick matrix `[a(ω,t)_{ij} Ĝ_{τ_i−τ_j}(P_i⁻, P_j⁺)]`: the matrix (20) with
the corrected diagonal blocks `G_{0⁻}` (arXiv:2512.12010v2, Eq. (20), p. 19, corrected as in
`bigGhat`). -/
def GhatW (β : ℝ) (h : Matrix Ω Ω ℂ) {s : ℕ} (Q : Fin s → Term Ω) (τ : Fin s → ℝ)
    (ω : Equiv.Perm (Fin s)) (t : Fin (s - 1) → ℝ) : Matrix (Slot Q) (Slot Q) ℂ :=
  fun x y => (aW ω t x.1 y.1 : ℂ) * bigGhat β h Q τ x y

open Classical in
/-- The function `h_τ(P_1, …, P_s, T, χ)` of Eq. (18), corrected: the sum over growing paths
`ω ∈ 𝒮(T)` of `∫_{[0,1]^{s−1}} p_{T,ω}(t) · D(T, χ, ω, t) dt`, where `D` is the signed minor of the
weighted corrected Wick matrix with the rows and columns contracted by `χ` deleted (it equals
`det G(T, χ, ω, t, ·)` up to the Laplace sign `(−1)^{Σ(a+b)} sgn(π)`, which is carried here instead of in
`α_{T,χ}`) (arXiv:2512.12010v2, Eq. (18), (20), pp. 17–19; Theorem 4.4, p. 43). -/
def hTau (β : ℝ) (h : Matrix Ω Ω ℂ) {s : ℕ} (Q : Fin s → Term Ω) (τ : Fin s → ℝ)
    (T : SimpleGraph (Fin s)) (χ : Assign Q T) : ℂ :=
  ∑ ω ∈ (Finset.univ.filter (fun ω : Equiv.Perm (Fin s) => IsGrowingPath T ω)),
    ∫ t in Set.Icc (0 : Fin (s - 1) → ℝ) 1,
      (pTw T ω t : ℂ) * signedMinor (GhatW β h Q τ ω t) (annSlot χ) (creSlot χ)

/-- The corrected sign of a term: `α'_P = (−1)^{m_P (m_P + 1)/2}` (the source's
`α_P = (−1)^{m_P (m_P − 1)/2}` belongs to the printed, uncorrected Wick formula (13)). -/
def alphaP (m : ℕ) : ℂ := (-1) ^ (m * (m + 1) / 2)

open Classical in
/-- The contribution of one tree `T` to the tree-determinant expansion (17), corrected:
`Σ_{χ ∈ 𝒜(T)} (Π_i α'_{P_i}) · Π_{(i,j) ∈ T} g_{τ_i,τ_j}(P_i, P_j, χ_ij) · h_τ(P_1, …, P_s, T, χ)`
(arXiv:2512.12010v2, Eq. (17), p. 17; Theorem 4.4, p. 43). -/
def treeSum (β : ℝ) (h : Matrix Ω Ω ℂ) {s : ℕ} (Q : Fin s → Term Ω) (τ : Fin s → ℝ)
    (T : SimpleGraph (Fin s)) : ℂ :=
  ∑ χ ∈ (Finset.univ.filter (fun χ : Assign Q T => IsValidAssign χ)),
    (∏ i, alphaP (Q i).m) * (∏ e, propag β h Q τ χ e) * hTau β h Q τ T χ

end CumulantFermion


