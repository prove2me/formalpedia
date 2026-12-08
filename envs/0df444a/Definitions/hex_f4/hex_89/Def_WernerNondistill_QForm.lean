-- Prove2me | Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
-- name    : WernerNondistill_QForm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:12.854628+00:00
-- url     : https://prove2.me/theorems/f4896a54-7416-535a-9466-5d4ebfd8949c
-- title:
--   Multi-copy partial traces $\mathrm{Tr}_J$, the form $q_k(\alpha,C)=\sum_J\alpha^{|J|}\|\mathrm{Tr}_JC\|_2^2$ and block tensor products
-- statement:
--   Let $H_1,\dots,H_k$ be finite-dimensional ($H_i=\mathbb C^{\iota_i}$, any dimension including $0$ and $1$) and $C\in L(H_1\otimes\cdots\otimes H_k)$. For $J\subseteq[k]$, $\mathrm{Tr}_JC$ is the partial trace over the copies **in** $J$, an operator on $\bigotimes_{i\notin J}H_i$, with $\mathrm{Tr}_\emptyset C=C$ and $\mathrm{Tr}_{[k]}C=\mathrm{Tr}\,C$. For real $\alpha$,
--   $$q_k(\alpha,C)=\sum_{J\subseteq[k]}\alpha^{|J|}\|\mathrm{Tr}_JC\|_2^2\qquad(15).$$
--   For $k=2$ this is $\|C\|_2^2+\alpha(\|\mathrm{Tr}_1C\|_2^2+\|\mathrm{Tr}_2C\|_2^2)+\alpha^2|\mathrm{Tr}C|^2$ (17).
--
--   For a partition of the copies into blocks $B_1,\dots,B_m$ and block factors $C_{B_r}\in L(\bigotimes_{i\in B_r}H_i)$, $C_{B_1}\otimes\cdots\otimes C_{B_m}$ has entries $\prod_rC_{B_r}(x|_{B_r},y|_{B_r})$ (77).
--
--   **Formalization Note.** The copies are indexed by a finite type (`Fin k` for $q_k$); a configuration is a function $\forall i,\iota_i$. A partition is a block map $\mathrm{blk}:[k]\to[m]$; empty blocks are allowed and carry a $1\times1$ scalar factor. For a block, $q_{|B_r|}$ is the same form with the copies of the block (a subtype) as copy index.
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Sec. 2.2, p. 4; Sec. 8, p. 14

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics

/-!
# Multi-copy partial traces, the partial-trace form `q_k(α, C)`, and block tensor products

Bharti, Gajjala, Haug, arXiv:2607.24479v1, Sec. 2.2, p. 4; Sec. 8, p. 14:

* "Let `[k] = {1, …, k}` and `H^k = H1 ⊗ ⋯ ⊗ Hk`. For `J ⊆ [k]`, let `Tr_J` denote partial trace
  over the factors indexed by `J`, with the conventions `Tr_∅ C = C` and `Tr_[k] C = Tr C`. For
  `α ∈ ℝ`, define `q_k(α, C) := ∑_{J⊆[k]} α^{|J|} ‖Tr_J C‖₂²` (15)."
* "Let `P = {B1, …, Bm}` be a partition of `[k]`, and suppose `C = C_{B1} ⊗ ⋯ ⊗ C_{Bm}`,
  `C_{Br} ∈ L(⊗_{i∈Br} Hi)` (77)."

**Encoding.** The copies are indexed by a finite type `κ` (for `q_k`, `κ = Fin k`); copy `i` carries
the space `ℂ^{ι i}` (an arbitrary finite index type, dimension `0` and `1` included), and
`H1 ⊗ ⋯ ⊗ Hk` has basis the configurations `∀ i, ι i`. `Tr_J C` is a matrix on the configurations of
the copies outside `J`; its entries sum `C` over the configurations of the copies in `J`. A
partition of the copies is a block map `blk : κ → Fin m` (block `r` is `{i // blk i = r}`; empty
blocks are allowed, their factor being a `1 × 1` scalar); the block factor `C_{Br}` acts on the
configurations of block `r`, and `C_{B1} ⊗ ⋯ ⊗ C_{Bm}` has entries `∏_r C_{Br}(x|_{Br}, y|_{Br})`.
For a block, `q_{|Br|}` is the same form with the copies of the block as copy index.
-/

open Matrix

namespace WernerNondistill

section

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Glue a configuration `z` of the copies in `J` and a configuration `x` of the copies outside
`J` into a configuration of all copies. -/
def merge (J : Finset κ) (z : ∀ i : {i // i ∈ J}, ι i) (x : ∀ i : {i // i ∉ J}, ι i) :
    ∀ i, ι i :=
  fun i => if h : i ∈ J then z ⟨i, h⟩ else x ⟨i, h⟩

/-- The partial trace `Tr_J C` over the copies in `J`, an operator on the copies outside `J`:
`(Tr_J C)_{x y} = ∑_z C_{(z,x),(z,y)}`. `Tr_∅ C` is `C` (reindexed) and `Tr_univ C` is the
`1 × 1` matrix `Tr C`. -/
def ptraceJ (J : Finset κ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    Matrix (∀ i : {i // i ∉ J}, ι i) (∀ i : {i // i ∉ J}, ι i) ℂ :=
  Matrix.of fun x y => ∑ z : (∀ i : {i // i ∈ J}, ι i), C (merge J z x) (merge J z y)

/-- The partial-trace form `q(α, C) = ∑_{J ⊆ copies} α^{|J|} ‖Tr_J C‖₂²` (Eq. (15)), `α ∈ ℝ`. -/
noncomputable def qForm (α : ℝ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) : ℝ :=
  ∑ J : Finset κ, α ^ J.card * frobSq (ptraceJ J C)

/-- The tensor product `C_{B1} ⊗ ⋯ ⊗ C_{Bm}` of block factors over the block map
`blk : κ → Fin m` (Eq. (77)): entries `∏_r C_{Br}(x|_{Br}, y|_{Br})`. -/
def blockTensor {m : ℕ} (blk : κ → Fin m)
    (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ) :
    Matrix (∀ i, ι i) (∀ i, ι i) ℂ :=
  Matrix.of fun x y => ∏ r : Fin m, Cb r (fun i => x i) (fun i => y i)

end

end WernerNondistill


