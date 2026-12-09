-- Prove2me | Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
-- name    : AdvFTQC_Codes_LinearCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T06:38:22.714583+00:00
-- url     : https://prove2.me/theorems/6378d10f-ace5-5a42-8348-0da4715b636f
-- title:
--   Linear codes over a finite field — dual code, distance, tensor product, component-wise product, puncturing (Definition 3.1, Section 3.1)
-- statement:
--   Definition 3.1 and the vector notation of Section 3.1 of Breuckmann, Golowich and Vazirani, *Fault-Tolerant Quantum Computation with Adversarial Errors* (arXiv:2608.16857v2, pp. 18–19).
--
--   Let $F$ be a field (in the paper, the finite field $\mathbb F_q$) and $N$ a finite coordinate set (the paper's $[n]$, or a product $[n_1]\times\dots\times[n_u]$). A classical linear code is a subspace $C\subseteq F^N$.
--
--   - **Dual.** $C^\perp=\{x\in F^N : x\cdot c=0 \text{ for all } c\in C\}$, where $x\cdot y=\sum_i x_iy_i$.
--   - **Distance.** $d(C)=\min_{c\in C\setminus\{0\}}|c|$, where $|c|$ is the Hamming weight (number of nonzero coordinates). It takes values in $\mathbb N\cup\{\infty\}$, and the minimum over the empty set (the zero code) is $\infty$.
--   - **Tensor product.** For codes $C_i\subseteq F^{N_i}$ indexed by a finite set $\iota$, $\bigotimes_i C_i=\operatorname{span}\{\bigotimes_i c_i : c_i\in C_i\}\subseteq F^{\prod_i N_i}$, where $(\bigotimes_i c_i)(x)=\prod_i c_i(x_i)$. For two factors this is the paper's $C\otimes C'$, the code of $N_1\times N_2$ arrays. For an empty index set the coordinate set is a single point and the tensor product is all of $F$.
--   - **Component-wise product.** $x*y=(x_iy_i)_i$. For $\beta\in F^N$, the code $\beta*C=\{\beta*c : c\in C\}$.
--   - **Puncturing.** For $B\subseteq N$, $C|_B=\{c|_B : c\in C\}\subseteq F^B$ (the restriction notation of Lemmas 3.7 and 4.5).
--   - **Words vanishing on $A$.** For $A\subseteq N$, the subspace $\{0\}^A\times F^{N\setminus A}=\{x : x_a=0 \text{ for all } a\in A\}$ (notation of Lemma 3.7).
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.1 and Section 3.1, pp. 18–19

import Mathlib

namespace AdvFTQC.Codes

/-!
Definition 3.1 and the vector notation of Section 3.1 (arXiv:2608.16857v2, pp. 18–19).

A classical linear code over a field `F` (the paper's `𝔽_q`) with coordinates indexed by a
finite type `N` (the paper's `[n]`, or a product `[n₁] × ⋯ × [n_u]`) is a subspace of `N → F`.
-/

variable {F : Type*} [Field F] {N : Type*} [Fintype N]

/-- Definition 3.1: the dual `C^⊥ = {x ∈ F^N : x · c = 0 for all c ∈ C}` with respect to the
standard bilinear form `x · y = ∑ᵢ xᵢ yᵢ`. -/
def dual (C : Submodule F (N → F)) : Submodule F (N → F) where
  carrier := {x | ∀ c ∈ C, x ⬝ᵥ c = 0}
  zero_mem' := by intro c _; simp
  add_mem' := by
    intro a b ha hb c hc
    simp [add_dotProduct, ha c hc, hb c hc]
  smul_mem' := by
    intro r a ha c hc
    simp [smul_dotProduct, ha c hc]

/-- Definition 3.1: the distance `d = min_{c ∈ C ∖ {0}} |c|` of a code, with `|c|` the Hamming
weight (number of nonzero coordinates). Valued in `ℕ∞`; the minimum over the empty set (the
zero code) is `⊤ = ∞`. -/
noncomputable def codeDistance [DecidableEq F] (C : Submodule F (N → F)) : ℕ∞ :=
  ⨅ c ∈ C, ⨅ (_ : c ≠ 0), (hammingNorm c : ℕ∞)

/-- The tensor-product word `⊗ᵢ cᵢ` of words `cᵢ ∈ F^{Nᵢ}`: the function
`x ↦ ∏ᵢ cᵢ(xᵢ)` on the product index set `∏ᵢ Nᵢ`. -/
def tensorVec {ι : Type*} [Fintype ι] {Nᵢ : ι → Type*} (c : ∀ i, Nᵢ i → F) :
    (∀ i, Nᵢ i) → F :=
  fun x => ∏ i, c i (x i)

/-- Definition 3.1: the tensor product `⊗ᵢ Cᵢ = span {⊗ᵢ cᵢ : cᵢ ∈ Cᵢ}` of codes
`Cᵢ ⊆ F^{Nᵢ}`, a code with coordinates `∏ᵢ Nᵢ` (for two factors this is the code of
`N₁ × N₂` matrices `C ⊗ C'`). For an empty index type the product index set is a point and the
tensor product is the whole one-dimensional space. -/
def tensorCode {ι : Type*} [Fintype ι] {Nᵢ : ι → Type*} (C : ∀ i, Submodule F (Nᵢ i → F)) :
    Submodule F ((∀ i, Nᵢ i) → F) :=
  Submodule.span F {v | ∃ c : ∀ i, Nᵢ i → F, (∀ i, c i ∈ C i) ∧ v = tensorVec c}

/-- Section 3.1: the component-wise product `x ∗ y = (xᵢ yᵢ)ᵢ`, as the linear map `y ↦ β ∗ y`. -/
def hadamardMul {P : Type*} (β : P → F) : (P → F) →ₗ[F] (P → F) where
  toFun y := fun p => β p * y p
  map_add' := by intro a b; funext p; simp [mul_add]
  map_smul' := by intro r a; funext p; simp [mul_left_comm]

/-- The code `β ∗ C = {β ∗ c : c ∈ C}`. -/
def weightCode {P : Type*} (β : P → F) (C : Submodule F (P → F)) : Submodule F (P → F) :=
  C.map (hadamardMul β)

/-- The restriction (puncturing) `C|_B = {c|_B : c ∈ C}` of a code to a set `B` of
coordinates (notation of Lemmas 3.7 and 4.5). -/
def puncture (C : Submodule F (N → F)) (B : Set N) : Submodule F (B → F) :=
  C.map (LinearMap.funLeft F F (Subtype.val : B → N))

/-- The subspace `{0}^A × F^{N ∖ A}` of words vanishing on the coordinates in `A`
(notation of Lemma 3.7). -/
def zeroOn (A : Set N) : Submodule F (N → F) where
  carrier := {x | ∀ a ∈ A, x a = 0}
  zero_mem' := by intro a _; rfl
  add_mem' := by
    intro x y hx hy a ha
    simp [hx a ha, hy a ha]
  smul_mem' := by
    intro r x hx a ha
    simp [hx a ha]

end AdvFTQC.Codes


