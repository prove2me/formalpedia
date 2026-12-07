-- Prove2me | Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp
-- name    : NeutronDiffQ_Interp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:54.28249+00:00
-- url     : https://prove2.me/theorems/e993678c-d889-5d28-b052-7c1cfba0b5fe
-- title:
--   Grid levels, interpolation operators, embeddings and the modified BPX preconditioner $F^d_L$
-- statement:
--   **Levels** (Definition 9). Level $l$ has mesh size $h=2^{-l}$ and $n^d_l=(2^l-1)^d$ interior nodes; $N^{(d)}_L=\sum_{l=1}^L n^d_l$. Vectors are 1-indexed with ghost entries $u_0=u_{n+1}=0$.
--
--   **Interpolation** (Definition 10). For $l<l'$, $I^d_{l\to l'}:\mathbb R^{n^d_l}\to\mathbb R^{n^d_{l'}}$ maps the level-$l$ nodal coefficient vector $u$ of a function $f=\sum_m u_m\varphi^{2^{-l}}_m\in V^{2^{-l}}_0([0,1]^d)$ to its level-$l'$ coefficient vector: $\sum_{m'}(I^d_{l\to l'}u)_{m'}\varphi^{2^{-l'}}_{m'}=f$.
--
--   **Embeddings** (Definition 11). $I^{d''}_{l\to L}=[0\ \cdots\ I^d_{l\to L}\ \cdots\ 0]\in\mathbb R^{n^d_L\times N^{(d)}_L}$ (block $l$ of a $1\times L$ block row), and $\hat I^d_{l\to l'}\in\mathbb R^{N^{(d)}_L\times N^{(d)}_L}$ has $I^d_{l\to l'}$ in block $(l',l)$ and zeros elsewhere.
--
--   **Preconditioner** (Definition 12).
--   $$F^d_L=\sum_{l=1}^L 2^{-l(2-d)/2}\,I^{d''}_{l\to L}.$$
--
--   Also: the spectral norm $\|M\|$, the $d$-fold Kronecker power $\bigotimes_{i=1}^d M$ and the Moore-Penrose pseudoinverse $M^+$ (the unique $X$ with $MXM=M$, $XMX=X$, $(MX)^T=MX$, $(XM)^T=XM$).
--
--   **Formalization Note** Level-$l$ nodes are $d$-tuples of 1D nodes, stored 0-based; a multilevel vector is indexed by pairs (block, node). $I^d_{l\to l'}$ is the matrix with the defining property of Definition 10, which is unique; for $l=l'$ it is the identity, as Definition 12's $l=L$ term requires. The $d$-fold Kronecker power is indexed by $d$-tuples, $(\bigotimes M)[u,v]=\prod_iM[u_i,v_i]$.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Definitions 9-12, pp. 19-22

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

/-!
Section VI.A-B of arXiv:2604.05098v2 (pp. 19-22): grid levels (Definition 9), interpolation
operators (Definition 10), operator embeddings (Definition 11), the modified BPX preconditioner
`F^d_L` (Definition 12), together with the spectral norm, the `d`-fold Kronecker power and the
Moore-Penrose pseudoinverse used by Lemmas 8-10, Theorem 7 and Theorem 9.

Level `l` has mesh size `h = 2^{-l}` and `n^d_l = (2^l − 1)^d` interior nodes, indexed by
`Node d (2^l) = Fin d → Fin (2^l − 1)` (0-based; the paper's vectors are 1-indexed).
-/

namespace NeutronDiffQ

/-- **Definition 9** (74): `n^d_l = (2^l − 1)^d`, the number of grid points at level `l`. -/
def nGrid (d l : ℕ) : ℕ := (2 ^ l - 1) ^ d

/-- **Definition 9** (75): `N^(d)_L = Σ_{l=1}^{L} n^d_l`. -/
def NGridTotal (d L : ℕ) : ℕ := ∑ l ∈ Finset.Icc 1 L, nGrid d l

/-- The ghost-node convention of Definition 9 (p. 19): a vector `v ∈ ℝ^k`, 1-indexed, extended by
`v_0 = v_{k+1} = 0` (and `0` beyond). -/
def ghost {k : ℕ} (v : Fin k → ℝ) (x : ℕ) : ℝ :=
  if h : 1 ≤ x ∧ x ≤ k then v ⟨x - 1, by omega⟩ else 0

/-- The defining property of Definition 10: `I` maps the level-`l` nodal coefficient vector of
every `f ∈ V^{2^{-l}}_0([0,1]^d)` to the level-`l'` nodal coefficient vector of the same `f`:
`Σ_{m'} (I u)_{m'} φ^{h'}_{m'} = Σ_m u_m φ^h_m` on `[0,1]^d`. -/
def IsInterpolation (d l l' : ℕ) (I : Matrix (Node d (2 ^ l')) (Node d (2 ^ l)) ℝ) : Prop :=
  ∀ (u : Node d (2 ^ l) → ℝ), ∀ x ∈ closedUnitCube d,
    ∑ m', (I *ᵥ u) m' * nodal d (2 ^ l') m' x = ∑ m, u m * nodal d (2 ^ l) m x

open Classical in
/-- **Definition 10** (p. 19): the interpolation operator `I^d_{l→l'} : ℝ^{n^d_l} → ℝ^{n^d_{l'}}`,
the matrix with the property `IsInterpolation` (unique by linear independence of the nodal basis;
it exists for `l ≤ l'`, and `I^d_{l→l} = I`). Junk `0` when no such matrix exists (`l' < l`). -/
noncomputable def interp (d l l' : ℕ) : Matrix (Node d (2 ^ l')) (Node d (2 ^ l)) ℝ :=
  if h : ∃ I, IsInterpolation d l l' I then h.choose else 0

/-- The 1D interpolation operator `I^1_{l→l'}` as a `(2^{l'}−1) × (2^l−1)` matrix. -/
noncomputable def interp1 (l l' : ℕ) : Matrix (Fin (2 ^ l' - 1)) (Fin (2 ^ l - 1)) ℝ :=
  (interp 1 l l').submatrix (fun p _ => p) (fun x _ => x)

/-- The product `I^d_{l+k−1→l+k} ⋯ I^d_{l+1→l+2} I^d_{l→l+1}` of one-level operators
(right-hand side of (78) with `L = l + k`). -/
noncomputable def interpChain (d l : ℕ) : (k : ℕ) → Matrix (Node d (2 ^ (l + k))) (Node d (2 ^ l)) ℝ
  | 0 => 1
  | k + 1 => interp d (l + k) (l + k + 1) * interpChain d l k

/-- The `d`-fold Kronecker power `⊗_{i=1}^d M`, indexed by `d`-tuples of indices
(`(⊗ M)[u, v] = ∏ᵢ M[uᵢ, vᵢ]`; with the lexicographic order on tuples this is the usual
Kronecker product). -/
def piKron {α β : Type*} (d : ℕ) (M : Matrix α β ℝ) : Matrix (Fin d → α) (Fin d → β) ℝ :=
  fun u v => ∏ i, M (u i) (v i)

/-- Index set of a multilevel vector in `ℝ^{N^(d)_L}`: block `s ∈ {1, …, L}` (stored as
`s : Fin L`, the paper's block `s + 1`) has the `n^d_{s+1}` nodes of level `s + 1`. -/
abbrev MLIdx (d L : ℕ) := Σ s : Fin L, Node d (2 ^ ((s : ℕ) + 1))

/-- **Definition 11** (3.), (88): `Î^d_{l→l'}`, the `L × L` block matrix with
`Î^d_{l→l'}[l', l] = I^d_{l→l'}` and all other blocks `0`. -/
noncomputable def interpHat (d L l l' : ℕ) : Matrix (MLIdx d L) (MLIdx d L) ℝ :=
  fun a b => if (a.1 : ℕ) + 1 = l' ∧ (b.1 : ℕ) + 1 = l then
    interp d ((b.1 : ℕ) + 1) ((a.1 : ℕ) + 1) a.2 b.2 else 0

/-- **Definition 11** (2.), (87): `I^{d''}_{l→L} = [0 ⋯ I^d_{l→L} ⋯ 0] ∈ ℝ^{n^d_L × N^(d)_L}`, the
`1 × L` block row with `I^d_{l→L}` in block `l`. -/
noncomputable def interpRow (d l L : ℕ) : Matrix (Node d (2 ^ L)) (MLIdx d L) ℝ :=
  fun a b => if (b.1 : ℕ) + 1 = l then interp d ((b.1 : ℕ) + 1) L a b.2 else 0

/-- **Definition 12** (91): the modified BPX preconditioner
`F^d_L = Σ_{l=1}^{L} 2^{−l(2−d)/2} I^{d''}_{l→L}`. -/
noncomputable def bpx (d L : ℕ) : Matrix (Node d (2 ^ L)) (MLIdx d L) ℝ :=
  ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (-((l : ℝ) * (2 - (d : ℝ)) / 2)) • interpRow d l L

/-- The spectral (`ℓ²` operator) norm of a real matrix. -/
noncomputable def specNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- The four Penrose equations: `X` is the Moore-Penrose pseudoinverse of `M`. -/
def IsMoorePenrose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (X : Matrix n m ℝ) :
    Prop :=
  M * X * M = M ∧ X * M * X = X ∧ (M * X)ᵀ = M * X ∧ (X * M)ᵀ = X * M

open Classical in
/-- The Moore-Penrose pseudoinverse `M⁺` (it exists and is unique for every real matrix). -/
noncomputable def pinv {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : Matrix n m ℝ :=
  if h : ∃ X, IsMoorePenrose M X then h.choose else 0

end NeutronDiffQ


