-- Prove2me | Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
-- name    : DepthOneCSS_CSSCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:16.525863+00:00
-- url     : https://prove2.me/theorems/edfb1dc3-1857-55f8-b767-f43370badf26
-- title:
--   Binary CSS codes: $S_X$, $S_Z$, $Y^\perp$, weights, $L_X$, $L_Z$, $d_X$, $d_Z$, $d$, $k$, partition distance
-- statement:
--   A set of qubits of a finite qubit set $\iota$ is identified with its indicator vector in $\mathbb F_2^\iota$. A **positive CSS code** $\mathrm{CSS}(S_X,S_Z)$ is a pair of subspaces of $\mathbb F_2^\iota$ (the supports of its X-type and Z-type stabilizers, all signs $+1$); it is **valid** when $S_X\subseteq S_Z^\perp$, where $Y^\perp$ is the set of vectors with even overlap with every member of $Y$. Its number of logical qubits is $k=\dim S_Z^\perp-\dim S_X$; it is a **stabilizer state** (no logical qubits) when $S_X=S_Z^\perp$. $L_X=S_Z^\perp\setminus S_X$ and $L_Z=S_X^\perp\setminus S_Z$ are the supports of nontrivial X- and Z-type logicals; $d_X$, $d_Z$ are their least weights and $d=\min(d_X,d_Z)$, all in $\mathbb N\cup\{\infty\}$ with $\min\emptyset=\infty$. A Pauli $X(a)Z(b)$ is a nontrivial logical when $a\in S_Z^\perp$, $b\in S_X^\perp$ and not ($a\in S_X$ and $b\in S_Z$). For a partition $B$ of the qubits (given by a part label for each qubit), the **partition distance** $d_{\mathrm{part}}(C;B)$ is the least number of parts met by the support of a nontrivial logical (mixed X/Z allowed), $\infty$ if there is none; $d_{\mathrm{part}}$ for the partition into single qubits is the mixed distance. The stabilizer group modulo phases is $S_X\times S_Z$. Also: the product code $S\otimes K$ on $\sigma\sqcup\kappa$ ($S_X\oplus K_X$, $S_Z\oplus K_Z$), relabelling of qubits, the all-plus kernel $(\mathbb F_2^\kappa,0)$, and qubit sets given by labels counted from one.
--
--   **Formalization Note** Encoding notes: qubits are finite types; a set of qubits is its indicator vector in 𝔽₂^qubits; distances are ℕ∞-valued with ∞ for an empty minimum.
-- source:
--   Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Sec. IV A p. 6; Sec. IV B p. 6; Sec. IV C p. 7

import Mathlib

set_option autoImplicit false

/-!
Binary CSS codes (Dua, Holmes, Gullans, Albert, *Qubit CSS codes with Universal Transversal
Gates*, arXiv:2610.06730v1, Sec. IV A, p. 6; Sec. IV B, p. 6; Sec. IV C, p. 7).

A set of qubits is identified with its indicator vector in `𝔽₂^ι` (`BVec ι`). A positive CSS code
`CSS(S_X, S_Z)` is given by the two subspaces `S_X`, `S_Z` of supports of its X-type and Z-type
stabilizers (all signs `+1`). `Y^⊥` is the space of vectors with even overlap with every member of
`Y`. Distances are `ℕ∞`-valued, so a code without logical qubits has distance `⊤ = ∞`
(Appendix A 4, p. 17: "a kernel without logical qubits contributes infinity").
-/

namespace DepthOneCSS

open Finset

/-- Binary vectors on the qubits `ι`: indicator vectors of sets of qubits (supports of
X-type or Z-type Pauli operators). -/
abbrev BVec (ι : Type*) := ι → ZMod 2

section Basic

variable {ι : Type*} [Fintype ι]

/-- `Y^⊥`: the vectors that meet every member of `Y` an even number of times (p. 6). -/
def perp (Y : Submodule (ZMod 2) (BVec ι)) : Submodule (ZMod 2) (BVec ι) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin (ZMod 2) (ZMod 2)) Y

/-- The support of a binary vector. -/
def supp [DecidableEq ι] (v : BVec ι) : Finset ι := univ.filter fun i => v i ≠ 0

/-- Hamming weight `wt(v)`: the number of qubits on which `X(v)` (or `Z(v)`) acts. -/
def wt [DecidableEq ι] (v : BVec ι) : ℕ := (supp v).card

/-- The indicator vector of a set of qubits. -/
def ind [DecidableEq ι] (L : Finset ι) : BVec ι := fun i => if i ∈ L then 1 else 0

/-- The support of a Pauli operator `X(a) Z(b)` (up to phase): the qubits where it acts
nontrivially. -/
def pauliSupp [DecidableEq ι] (a b : BVec ι) : Finset ι :=
  univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0

end Basic

/-- A positive CSS code `CSS(S_X, S_Z)` on the qubits `ι` (p. 6): `SX` and `SZ` collect the
supports of its X-type and Z-type stabilizers, all with sign `+1`. Commutation of the
stabilizers, `SX ⊆ SZ^⊥`, is the separate predicate `IsValid`. -/
structure CSSCode (ι : Type*) where
  /-- The supports of the X-type stabilizers. -/
  SX : Submodule (ZMod 2) (BVec ι)
  /-- The supports of the Z-type stabilizers. -/
  SZ : Submodule (ZMod 2) (BVec ι)

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stabilizers commute: `S_X ⊆ S_Z^⊥`. -/
def IsValid (C : CSSCode ι) : Prop := C.SX ≤ perp C.SZ

/-- Number of logical qubits `k = dim S_Z^⊥ − dim S_X`. -/
noncomputable def numLogical (C : CSSCode ι) : ℕ :=
  Module.finrank (ZMod 2) (perp C.SZ) - Module.finrank (ZMod 2) C.SX

/-- A code without logical qubits (a stabilizer state): `S_X = S_Z^⊥` (p. 6). -/
def IsStabilizerState (C : CSSCode ι) : Prop := C.SX = perp C.SZ

/-- `L_X(C)`: supports of nontrivial X-type logical operators (commute with every stabilizer,
not a stabilizer) (p. 6). -/
def LX (C : CSSCode ι) : Set (BVec ι) := {v | v ∈ perp C.SZ ∧ v ∉ C.SX}

/-- `L_Z(C)`: supports of nontrivial Z-type logical operators. -/
def LZ (C : CSSCode ι) : Set (BVec ι) := {v | v ∈ perp C.SX ∧ v ∉ C.SZ}

/-- X distance `d_X(C)`: smallest weight of a nontrivial X-type logical (`⊤` if none). -/
noncomputable def dX (C : CSSCode ι) : ℕ∞ := ⨅ v ∈ C.LX, (wt v : ℕ∞)

/-- Z distance `d_Z(C)`. -/
noncomputable def dZ (C : CSSCode ι) : ℕ∞ := ⨅ v ∈ C.LZ, (wt v : ℕ∞)

/-- Distance `d(C) = min(d_X, d_Z)` (p. 6). -/
noncomputable def dist (C : CSSCode ι) : ℕ∞ := min C.dX C.dZ

/-- `X(a) Z(b)` (any phase) is a nontrivial logical operator: it commutes with every stabilizer
and is not a stabilizer up to phase. -/
def IsNontrivialLogical (C : CSSCode ι) (a b : BVec ι) : Prop :=
  a ∈ perp C.SZ ∧ b ∈ perp C.SX ∧ ¬ (a ∈ C.SX ∧ b ∈ C.SZ)

/-- Number of parts of the partition `B` (given by the part label of every qubit) that a set of
qubits meets. -/
def partsMet {β : Type*} [DecidableEq β] (B : ι → β) (s : Finset ι) : ℕ := (s.image B).card

/-- Partition distance `d_part(C; B)` (p. 7): the fewest parts of `B` that together carry a
nontrivial logical operator (mixed X/Z logicals allowed; `⊤` if there is none). The partition
is given by its part-label function `B`. -/
noncomputable def partDist {β : Type*} [DecidableEq β] (C : CSSCode ι) (B : ι → β) : ℕ∞ :=
  ⨅ p ∈ {p : BVec ι × BVec ι | C.IsNontrivialLogical p.1 p.2},
    (partsMet B (pauliSupp p.1 p.2) : ℕ∞)

/-- Minimum weight of a nontrivial logical operator, mixed X/Z logicals allowed: the partition
distance of the partition into single qubits. -/
noncomputable def mixedDist (C : CSSCode ι) : ℕ∞ := C.partDist id

/-- The stabilizer group modulo phases, as the binary space of pairs `(a, b)` with
`X(a) Z(b)` a stabilizer: `S_X × S_Z`. -/
def stabPairs (C : CSSCode ι) : Submodule (ZMod 2) (BVec ι × BVec ι) := C.SX.prod C.SZ

/-- Weight of the Pauli operator `X(a) Z(b)`. -/
def pairWt (p : BVec ι × BVec ι) : ℕ := (pauliSupp p.1 p.2).card

/-- A CSS code from lists of X-check and Z-check supports. -/
def ofChecks (xs zs : List (BVec ι)) : CSSCode ι :=
  ⟨Submodule.span (ZMod 2) {v | v ∈ xs}, Submodule.span (ZMod 2) {v | v ∈ zs}⟩

end CSSCode

section Product

variable {σ κ : Type*}

/-- The vector on `σ ⊕ κ` with seed part `a` and kernel part `u`. -/
def joinVec (a : BVec σ) (u : BVec κ) : BVec (σ ⊕ κ) := Sum.elim a u

/-- `A ⊕ B ⊆ 𝔽₂^{σ ⊕ κ}`: vectors whose `σ` part lies in `A` and `κ` part in `B`. -/
def prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ)) :
    Submodule (ZMod 2) (BVec (σ ⊕ κ)) :=
  A.comap (LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inl) ⊓
    B.comap (LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inr)

/-- The product code `S ⊗ K` on `σ ⊕ κ` (p. 6). -/
def CSSCode.prod (S : CSSCode σ) (K : CSSCode κ) : CSSCode (σ ⊕ κ) :=
  ⟨prodSub S.SX K.SX, prodSub S.SZ K.SZ⟩

/-- Relabel the qubits of a code along `e : ι → ι'` read backwards: the code on `ι'` whose
supports are `v ∘ e.symm`. -/
def CSSCode.reindex {ι ι' : Type*} (e : ι ≃ ι') (C : CSSCode ι) : CSSCode ι' :=
  ⟨C.SX.map (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm),
    C.SZ.map (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm)⟩

/-- The all-plus kernel `|+⟩^{⊗r}`: stabilized by every `X_q` and by no Z-type operator
(`K_X = 𝔽₂^r`, `K_Z = 0`) (p. 6). -/
def allPlus (κ : Type*) : CSSCode κ := ⟨⊤, ⊥⟩

end Product

/-- The set of qubits labelled `l` (labels counted from one, as in the paper) in `Fin n`:
qubit index `i` carries label `i + 1`. -/
def lab {n : ℕ} (l : List ℕ) : BVec (Fin n) := fun i => if i.val + 1 ∈ l then 1 else 0

/-- The same set as a `Finset`. -/
def labSet {n : ℕ} (l : List ℕ) : Finset (Fin n) := univ.filter fun i => i.val + 1 ∈ l

end DepthOneCSS


