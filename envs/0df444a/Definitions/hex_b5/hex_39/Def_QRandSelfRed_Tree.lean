-- Prove2me | Definitions.hex_b5.hex_39.Def_QRandSelfRed_Tree
-- name    : QRandSelfRed_Tree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:43.931438+00:00
-- url     : https://prove2.me/theorems/b5396992-ec42-56e2-8329-b8301f254f7b
-- title:
--   The consistency tree 𝒯_x, node vectors, selected values, bad and minimal bad nodes (Section 4.2, Definition 4.3)
-- statement:
--   Section 4.2 (pp. 21-22). For $x\in\mathbb F^n$ and block size $b\ge1$, $[n]$ is cut into the consecutive blocks $[\ell b,(\ell+1)b)\cap[0,n)$, padded with zero blocks to $2^h$ leaves, $h=\lceil\log_2\lceil n/b\rceil\rceil$ (`treeHeight`). Nodes are pairs $(d,i)$, $d\le h$, $i<2^d$ (the string $u\in\{0,1\}^d$), with children $(d+1,2i)$, $(d+1,2i+1)$, root $(0,0)$ and leaves at depth $h$; `numNodes h` $=N_{\mathcal T}=2^{h+1}-1$. `nodeVec x b u` $=v_u$, the sum of the leaf vectors below $u$, i.e. $x$ restricted to the coordinates in $[i2^{h-d}b,(i+1)2^{h-d}b)$. `IsBad M x b y u` is Definition 4.3 for labels $y$: a leaf is bad if $y_u\ne Mv_u$, an internal node if $y_u\ne y_{u0}+y_{u1}$; `IsMinimalBad` adds that no proper descendant is bad. `selLabel` gives the selected values $y_u=\mathrm{Select}(v_u,\mathcal L_{G,\Omega}(v_u))$.
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Section 4.2 and Definition 4.3, p. 22

import Definitions.hex_c8.hex_0c.Def_QRandSelfRed_Classical

/-!
# The consistency tree, selected values and bad nodes (Section 4.2, Definition 4.3)

arXiv:2609.39823v1, Section 4.2, pp. 21-22.

Fix `x ∈ 𝔽^n` and the block size `b ≥ 1`. `[n]` is cut into the consecutive blocks
`[ℓb, (ℓ+1)b) ∩ [0, n)`; their number `⌈n/b⌉` is padded with zero blocks to
`b' = 2^h`, `h = ⌈log₂ ⌈n/b⌉⌉` (so `b' = O(n/b)`). The balanced binary tree `𝒯_x` of height
`h` has the nodes `u = (d, i)`, `d ≤ h`, `i < 2^d` (the string `u ∈ {0,1}^d` read in
binary); the children of `(d, i)` are `(d+1, 2i)` and `(d+1, 2i+1)`, the root is `(0, 0)`,
the leaves are the nodes of depth `h`. The node `(d, i)` lies above the leaves
`i 2^{h−d}, …, (i+1) 2^{h−d} − 1`, so `v_u` (the sum of the leaf vectors below `u`) is the
restriction of `x` to the coordinates in `[i 2^{h−d} b, (i+1) 2^{h−d} b)`. The root vector is
`x`, each leaf vector has weight `≤ b`, `N_𝒯 = 2^{h+1} − 1`.

Selected values: `y_u := Select(v_u, ℒ_{G,Ω}(v_u))`. Definition 4.3: a leaf `u` is bad if
`y_u ≠ M v_u`; an internal node `u` is bad if `y_u ≠ y_{u0} + y_{u1}`; a bad node is
minimal if none of its proper descendants is bad. `IsBad` and `IsMinimalBad` take arbitrary
labels `y`; `selLabel` gives the paper's selected values.
-/

namespace QRandSelfRed

open Matrix

/-- Height `h = ⌈log₂ ⌈n/b⌉⌉` of the consistency tree. -/
def treeHeight (n b : ℕ) : ℕ := Nat.clog 2 ((n + b - 1) / b)

/-- Nodes of a balanced binary tree of height `h`: `(d, i)` with `d ≤ h`, `i < 2^d`. -/
abbrev Node (h : ℕ) : Type := Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ))

/-- Number of nodes `N_𝒯 = 2^{h+1} − 1`. -/
def numNodes (h : ℕ) : ℕ := 2 ^ (h + 1) - 1

/-- The root. -/
def Node.root (h : ℕ) : Node h := ⟨0, ⟨0, by simp⟩⟩

/-- A node is a leaf iff its depth is `h`. -/
def Node.IsLeaf {h : ℕ} (u : Node h) : Prop := (u.1 : ℕ) = h

/-- The child `u0` (`c = false`) or `u1` (`c = true`) of an internal node. -/
def Node.child {h : ℕ} (u : Node h) (hu : (u.1 : ℕ) < h) (c : Bool) : Node h :=
  ⟨⟨u.1 + 1, by omega⟩, ⟨2 * u.2 + c.toNat, by
    have h1 := u.2.2
    have h2 : c.toNat ≤ 1 := Bool.toNat_le c
    simp only [pow_succ]
    omega⟩⟩

/-- `u'` is a proper descendant of `u`. -/
def Node.IsProperDesc {h : ℕ} (u' u : Node h) : Prop :=
  (u.1 : ℕ) < u'.1 ∧ (u'.2 : ℕ) / 2 ^ ((u'.1 : ℕ) - u.1) = u.2

/-- First coordinate covered by `u`: `i 2^{h−d} b`. -/
def Node.lo {h : ℕ} (b : ℕ) (u : Node h) : ℕ := u.2 * 2 ^ (h - u.1) * b

/-- One past the last coordinate covered by `u`: `(i+1) 2^{h−d} b`. -/
def Node.hi {h : ℕ} (b : ℕ) (u : Node h) : ℕ := (u.2 + 1) * 2 ^ (h - u.1) * b

/-- The node vector `v_u`: the restriction of `x` to the coordinates covered by `u`. -/
def nodeVec {𝔽 : Type} [Zero 𝔽] {n : ℕ} (x : Fin n → 𝔽) (b : ℕ) {h : ℕ} (u : Node h) :
    Fin n → 𝔽 :=
  fun j => if u.lo b ≤ (j : ℕ) ∧ (j : ℕ) < u.hi b then x j else 0

variable {𝔽 : Type} [Field 𝔽] {n : ℕ}

/-- Definition 4.3 (p. 22) for labels `y`: a leaf is bad if `y_u ≠ M v_u`, an internal node
if `y_u ≠ y_{u0} + y_{u1}`. -/
def IsBad (M : Matrix (Fin n) (Fin n) 𝔽) (x : Fin n → 𝔽) (b : ℕ) {h : ℕ}
    (y : Node h → Fin n → 𝔽) (u : Node h) : Prop :=
  if hu : (u.1 : ℕ) < h then y u ≠ y (u.child hu false) + y (u.child hu true)
  else y u ≠ M *ᵥ nodeVec x b u

/-- A bad node none of whose proper descendants is bad (Definition 4.3). -/
def IsMinimalBad (M : Matrix (Fin n) (Fin n) 𝔽) (x : Fin n → 𝔽) (b : ℕ) {h : ℕ}
    (y : Node h → Fin n → 𝔽) (u : Node h) : Prop :=
  IsBad M x b y u ∧ ∀ u' : Node h, u'.IsProperDesc u → ¬ IsBad M x b y u'

variable [Fintype 𝔽] [DecidableEq 𝔽]

/-- The selected value `y_u = Select(v_u, ℒ_{G,Ω}(v_u))` (p. 22). -/
noncomputable def selLabel (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽))
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ} (Ω : Table 𝔽 n G.length t R)
    (x : Fin n → 𝔽) (b : ℕ) {h : ℕ} (u : Node h) : Fin n → 𝔽 :=
  select M (nodeVec x b u) (candList O G Ω (nodeVec x b u))

end QRandSelfRed


