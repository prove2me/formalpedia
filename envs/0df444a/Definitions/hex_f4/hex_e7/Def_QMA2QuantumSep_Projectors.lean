-- Prove2me | Definitions.hex_f4.hex_e7.Def_QMA2QuantumSep_Projectors
-- name    : QMA2QuantumSep_Projectors
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:42.053476+00:00
-- url     : https://prove2.me/theorems/f4e77004-09a5-57a7-a0e1-0092b7012de9
-- title:
--   Permutation operators, $\Pi^{d,k}_{\mathrm{anti}}$, $\Pi^{d,k}_{\mathrm{sym}}$, $\Pi^\pm_d$ across $(12\,|\,34)$, $h_{\mathrm{Sep}}$, $J_{\pi,\sigma}$ and the zero-padding embedding
-- statement:
--   Operators on $\mathbb C^\iota$ are complex matrices indexed by a finite type; $(\mathbb C^d)^{\otimes k}$ is indexed by $x:[k]\to[d]$.
--
--   - **Permutation operator** $R_\pi$ on $(\mathbb C^d)^{\otimes k}$, $\pi\in S_k$: $R_\pi(v_1\otimes\cdots\otimes v_k)=v_{\pi^{-1}(1)}\otimes\cdots\otimes v_{\pi^{-1}(k)}$, i.e. $\langle x|R_\pi|y\rangle=1$ iff $x\circ\pi=y$.
--   - $\Pi^{d,k}_{\mathrm{anti}}=\frac1{k!}\sum_{\pi\in S_k}\operatorname{sgn}(\pi)R_\pi$ (4) and $\Pi^{d,k}_{\mathrm{sym}}=\frac1{k!}\sum_{\pi}R_\pi$ (5).
--   - $\Pi^-_d:=\Pi^{d,4}_{\mathrm{anti}}$ and $\Pi^+_d:=\Pi^{d,4}_{\mathrm{sym}}$, regarded as operators on $A\otimes B$ with $A$ = systems 1, 2 and $B$ = systems 3, 4, $A=B=(\mathbb C^d)^{\otimes2}$.
--   - **Product value** (Definition 3.1): $h_{\mathrm{Sep}}(P)=\max_{\|\alpha\|=\|\beta\|=1}\langle\alpha|\langle\beta|P|\alpha\rangle|\beta\rangle$.
--   - **Basic local-unitary invariants** (§4.2): for $t\ge1$ and $\pi,\sigma\in S_t$, $J_{\pi,\sigma}(P)=\operatorname{tr}[P^{\otimes t}(R^A_\pi\otimes R^B_\sigma)]$, where $R^A_\pi$ permutes the $t$ copies of $A$ and $R^B_\sigma$ the $t$ copies of $B$.
--   - **Zero-padding**: for $d^2\le D$, an operator $X$ on $\mathbb C^{d^2}\otimes\mathbb C^{d^2}$ is placed on $\mathbb C^D\otimes\mathbb C^D$ along the isometry $\mathbb C^{d^2}\hookrightarrow\mathbb C^D$ onto the first $d^2$ coordinates on each side, and is $0$ elsewhere.
--   - The rank-one product projector $\psi\otimes\phi=|\psi\rangle\langle\psi|\otimes|\phi\rangle\langle\phi|$ and local-unitary conjugation $X\mapsto(U\otimes V)X(U\otimes V)^\dagger$ on $\mathbb C^D\otimes\mathbb C^D$.
--
--   **Formalization Note** $h_{\mathrm{Sep}}$ is the real supremum of the values $\operatorname{Re}\langle\alpha\otimes\beta|P|\alpha\otimes\beta\rangle$ over unit vectors; for PSD $P$ these are real, and the supremum is attained (compact unit spheres), so it is the paper's maximum. $J_{\pi,\sigma}$ is written as the basis sum $\sum_y\prod_iP_{y_i,(y_{\pi^{-1}i}^A,\,y_{\sigma^{-1}i}^B)}$, which is the trace above with the stated convention for $R_\pi$. The paper's preamble to Lemma 4.3 embeds each system $\mathbb C^d\hookrightarrow\mathbb C^{\sqrt D}$; here the local space $\mathbb C^{d^2}$ goes to the first $d^2$ coordinates of $\mathbb C^D$, which needs no square $D$ and is also a local isometric embedding.
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Definitions 3.1, 3.3, 3.4 and Eqs. (4)–(5), pp. 9–10; §4, p. 10; §4.2, pp. 11–13; §5, p. 14

import Mathlib

set_option autoImplicit false

open Matrix

/-!
Permutation operators, the antisymmetric and symmetric projectors, `Π^±_d` across `(12 | 34)`, the
product value `h_Sep`, the basic local-unitary invariants `J_{π,σ}` and the zero-padding embedding
(Bostanci, Grewal, Haferkamp, Huang, Hwang, Natarajan, Nirkhe, *A quantum oracle separation between
QMA(2) and QMA*, arXiv:2609.02865v1, Definition 3.1, p. 9; §3.1, Eqs. (4)–(5), pp. 9–10;
§4 preamble, p. 10; §4.2, p. 12; preamble of Lemma 4.3, p. 13; §5, p. 14).

Operators on a finite-dimensional space `ℂ^ι` are complex matrices indexed by a finite type `ι`;
`(ℂ^d)^{⊗k}` is indexed by `Fin k → Fin d` and a bipartite space `A ⊗ B` by `α × β`.
-/

namespace QMA2QuantumSep

/-- The permutation operator `R_π` on `(ℂ^d)^{⊗k}` (p. 9):
`R_π (v_1 ⊗ ⋯ ⊗ v_k) = v_{π⁻¹(1)} ⊗ ⋯ ⊗ v_{π⁻¹(k)}`. On basis vectors `R_π |y⟩ = |y ∘ π⁻¹⟩`, so the
matrix entry `⟨x| R_π |y⟩` is `1` iff `x ∘ π = y`. -/
def permOp (d k : ℕ) (π : Equiv.Perm (Fin k)) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  fun x y => if x ∘ π = y then 1 else 0

/-- The antisymmetric projector `Π^{d,k}_anti = (1/k!) Σ_{π ∈ S_k} sgn(π) R_π`, Eq. (4), p. 9. -/
noncomputable def antiProj (d k : ℕ) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  (1 / (Nat.factorial k : ℂ)) • ∑ π : Equiv.Perm (Fin k), ((Equiv.Perm.sign π : ℤ) : ℂ) • permOp d k π

/-- The symmetric projector `Π^{d,k}_sym = (1/k!) Σ_{π ∈ S_k} R_π`, Eq. (5), p. 10. -/
noncomputable def symProj (d k : ℕ) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  (1 / (Nat.factorial k : ℂ)) • ∑ π : Equiv.Perm (Fin k), permOp d k π

/-- The four systems of `(ℂ^d)^{⊗4}` grouped as `(12 | 34)`: the bipartite index
`((x₁, x₂), (x₃, x₄))` of `A ⊗ B`, `A = B = (ℂ^d)^{⊗2}`, read as the index `(x₁, x₂, x₃, x₄)`. -/
def split4 {d : ℕ} (p : (Fin d × Fin d) × (Fin d × Fin d)) : Fin 4 → Fin d :=
  ![p.1.1, p.1.2, p.2.1, p.2.2]

/-- `Π⁻_d := Π^{d,4}_anti` as a bipartite operator on `A ⊗ B` with `A` = systems 1, 2 and
`B` = systems 3, 4 (§4, p. 10). -/
noncomputable def piMinus (d : ℕ) :
    Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ :=
  fun p p' => antiProj d 4 (split4 p) (split4 p')

/-- `Π⁺_d := Π^{d,4}_sym` as a bipartite operator on `A ⊗ B` with `A` = systems 1, 2 and
`B` = systems 3, 4 (§4, p. 10). -/
noncomputable def piPlus (d : ℕ) :
    Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ :=
  fun p p' => symProj d 4 (split4 p) (split4 p')

/-- A unit vector of `ℂ^ι`: `Σ_i |v_i|² = 1`. -/
def IsUnitVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : Prop :=
  ∑ i, Complex.normSq (v i) = 1

/-- The product value `h_Sep(P) = max_{‖α‖ = ‖β‖ = 1} ⟨α|⟨β| P |α⟩|β⟩` of an operator `P` on
`A ⊗ B` (Definition 3.1, p. 9), over unit vectors `α ∈ ℂ^α`, `β ∈ ℂ^β`.

**Formalization Note** Written as the real `sSup` of the (real parts of the) values
`⟨α ⊗ β| P |α ⊗ β⟩`; for positive semidefinite `P` (the paper's domain) these values are real, the set
is nonempty when both factors are nonempty and bounded by the operator norm, and the supremum is
attained (unit spheres are compact), so it is the paper's maximum. -/
noncomputable def hSep {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (a : α → ℂ) (b : β → ℂ), IsUnitVec a ∧ IsUnitVec b ∧
    r = (star (fun i : α × β => a i.1 * b i.2) ⬝ᵥ P.mulVec (fun i => a i.1 * b i.2)).re}

/-- The basic local-unitary invariant `J_{π,σ}(P) = tr[P^{⊗t} (R^A_π ⊗ R^B_σ)]` (§4.2, p. 12) of an
operator `P` on `A ⊗ B`, where `R^A_π` permutes the `t` copies of `A` and `R^B_σ` the `t` copies of
`B` (with `R_π` as in `permOp`).

**Formalization Note** The trace is written in the computational basis of `(A ⊗ B)^{⊗t}`, indexed by
`y : Fin t → α × β`: `(P^{⊗t})_{y, y'} = Π_i P_{y_i, y'_i}` and `⟨y'| R^A_π ⊗ R^B_σ |y⟩ = 1` iff
`y'_{π i}.A = y_i.A` and `y'_{σ i}.B = y_i.B` for all `i` (the entry rule of `permOp` on each side),
i.e. `y'_i = (y_{π⁻¹ i}.A, y_{σ⁻¹ i}.B)`, so
`J_{π,σ}(P) = Σ_y Π_i P_{y_i, (y_{π⁻¹ i}.A, y_{σ⁻¹ i}.B)}`. -/
noncomputable def jInv {α β : Type*} [Fintype α] [Fintype β] {t : ℕ}
    (π σ : Equiv.Perm (Fin t)) (P : Matrix (α × β) (α × β) ℂ) : ℂ :=
  ∑ y : Fin t → α × β, ∏ i, P (y i) ((y (π.symm i)).1, (y (σ.symm i)).2)

/-- Decoding the first `d²` basis vectors of `ℂ^D` as `ℂ^d ⊗ ℂ^d`: the index `i < d²` is the pair
`(i / d, i % d)`; larger indices are outside the embedded subspace. This is the fixed local isometric
embedding `ℂ^{d²} ↪ ℂ^D` (onto the first `d²` coordinates) used when `d² ≤ D` (p. 13, p. 14). -/
def embedIdx (d D : ℕ) (i : Fin D) : Option (Fin d × Fin d) :=
  if h : (i : ℕ) < d * d then
    some (⟨(i : ℕ) / d, Nat.div_lt_of_lt_mul h⟩,
      ⟨(i : ℕ) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))⟩)
  else none

/-- The zero-padding of an operator `X` on `(ℂ^d)^{⊗2} ⊗ (ℂ^d)^{⊗2}` into `ℂ^D ⊗ ℂ^D` along the
local embedding `embedIdx d D` on each side: `X` on the embedded subspace `ℂ^{d²} ⊗ ℂ^{d²}`, `0`
elsewhere (§4.2 preamble of Lemma 4.3, p. 13; §5, p. 14). For `d² ≤ D` this is `(ι ⊗ ι) X (ι ⊗ ι)†`
with the isometry `ι : ℂ^{d²} → ℂ^D` onto the first `d²` coordinates. -/
def padOp (d D : ℕ)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  fun x y =>
    match embedIdx d D x.1, embedIdx d D x.2, embedIdx d D y.1, embedIdx d D y.2 with
    | some a, some b, some a', some b' => X (a, b) (a', b')
    | _, _, _, _ => 0

/-- The rank-one product projector `ψ ⊗ ϕ = |ψ⟩⟨ψ| ⊗ |ϕ⟩⟨ϕ|` on `ℂ^D ⊗ ℂ^D` (for unit `ψ, ϕ`). -/
def prodProj {D : ℕ} (ψ ϕ : Fin D → ℂ) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  fun x y => ψ x.1 * star (ψ y.1) * (ϕ x.2 * star (ϕ y.2))

/-- Conjugation by a local unitary: `(U ⊗ V) X (U ⊗ V)†` on `ℂ^D ⊗ ℂ^D`. -/
def luConj {D : ℕ} (U V : Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  Matrix.kroneckerMap (· * ·) U V * X * (Matrix.kroneckerMap (· * ·) U V)ᴴ

end QMA2QuantumSep


