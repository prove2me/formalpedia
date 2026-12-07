-- Prove2me | Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
-- name    : KDistinctLB_Partitions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:01.830879+00:00
-- url     : https://prove2.me/theorems/98ca6828-8ae8-5126-a4ac-e95947932017
-- title:
--   Partitions, the strict and relaxed Equal Element Problems, orbits and finding $k$ equal elements
-- statement:
--   1. A **partition** $\mu$ of $[n]$ is a set of non-empty pairwise disjoint blocks covering $[n]$ (Definition 4.1); $|\mu|$ is the number of blocks and $\mathbb Z_q^\mu$ the set of maps from blocks to $\mathbb Z_q$. For $z\in\mathbb Z_q^\mu$, $z{\uparrow}\mu\in\mathbb Z_q^n$ has $(z{\uparrow}\mu)_i=z_B$ for $i\in B$ (Eq. (4.1)).
--   2. A string $x$ **agrees** to $\mu$ if $x_i=x_j$ exactly when $i,j$ lie in the same block. In the **strict** Equal Element Problem (Definition 4.2) a type $\mu$ is drawn from $(p_\mu)$ and then $y$ uniformly among the strings agreeing to $\mu$. In the **relaxed** problem (Definition 4.3) $z\in\mathbb Z_q^\mu$ is drawn uniformly and the input is $(\mu,z{\uparrow}\mu)$, so $p_{\mu,z\uparrow\mu}=p_\mu/q^{|\mu|}$; $\mathcal Y$ has the basis $|\mu,z\rangle$.
--   3. For $\sigma\in\mathbb Z_q^n$, $\tau(B)=\sum_{i\in B}\sigma(i)$; $S[\mu,\tau]=\{\sigma:\sum_{i\in B}\sigma(i)=\tau(B)\ \forall B\}$ and $S^\triangle[\mu,\tau]=\{\sigma\in S[\mu,\tau]:\operatorname{supp}\sigma\in L^\triangle_\mu\}$; $|\tau|$ is the number of blocks with $\tau(B)\ne0$.
--   4. The **Fourier basis** of $\mathcal Y_\mu$: $|\mu,\hat\tau\rangle=q^{-|\mu|/2}\sum_{z}\omega_q^{\sum_B\tau(B)z_B}|\mu,z\rangle$ (Eq. (4.4)).
--   5. **Orbit** (Definition 5.1): $\pi(\mu)=\{\pi(B):B\in\mu\}$ for $\pi\in S_n$; the orbit of $\mu$ is $\{\pi(\mu):\pi\in S_n\}$, with the uniform distribution.
--   6. **Finding $k$ equal elements** (Definition 4.7): responses are the $k$-subsets $\rho\subseteq[n]$, $\rho\in R_\mu$ iff $\rho$ lies inside a block of $\mu$, and $L^+_\mu=\{S:|S\cap B|\ge k$ for some $B\in\mu\}$. **$k$-Distinctness** (Definition 4.8): every $\mu$ has exactly one $k$-block and all other blocks smaller.
--
--   **Formalization Note** A partition is an equivalence relation `Setoid (Fin n)`; its blocks are the classes (`Quotient μ`). Types are given with a map `part` to partitions, which covers collections of partitions and of highlighted partitions. On an empty strict type (no string agrees to $\mu$) Lean's division gives probability $0$.
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, pp. 25–28, Definitions 4.1–4.3, 4.7, 4.8, Eqs. (4.1)–(4.4), p. 27 (S[μ,τ]); Definition 5.1, p. 28

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

/-!
# Partitions, the Equal Element Problem and finding `k` equal elements (Belovs, Sections 4–5)

A. Belovs, *Tight Quantum Lower Bound for k-Distinctness*, arXiv:2604.05133v2,
Definition 4.1 (p. 25), Definition 4.2 (p. 25), Eq. (4.1) and Definition 4.3 (pp. 25–26),
Eqs. (4.3)–(4.4) (p. 26), the sets `S[μ,τ]`, `S^△[μ,τ]` (p. 27), Definition 4.7 (p. 28),
Definition 4.8 (p. 28), Definition 5.1 (p. 28).

Conventions.
* A partition of `[n]` (Definition 4.1) is an equivalence relation `μ : Setoid (Fin n)`; its
  blocks are the equivalence classes, i.e. the elements of `Quotient μ`, and `ℤ_q^μ` is
  `Quotient μ → ZMod q`.
* The types of an Equal Element Problem are given by a map `part : M → Setoid (Fin n)`
  (`M` a collection of partitions, or of highlighted partitions, Section 6).
* The relaxed register `Y` has the standard basis `|μ, z⟩`, `μ ∈ M`, `z ∈ ℤ_q^μ`
  (Section 4.2), standing for the input `(μ, z↑μ)`.
-/

noncomputable section

open Classical

namespace KDistinctLB

variable {n q : ℕ} [NeZero q]

/-- The block of `i` in the partition `μ`. -/
abbrev blk (μ : Setoid (Fin n)) (i : Fin n) : Quotient μ := Quotient.mk μ i

/-- The block `b ∈ μ` as a subset of `[n]`. -/
def blockSet (μ : Setoid (Fin n)) (b : Quotient μ) : Finset (Fin n) :=
  Finset.univ.filter fun i => blk μ i = b

/-- The size `|B|` of the block `B = b`. -/
def blockSize (μ : Setoid (Fin n)) (b : Quotient μ) : ℕ := (blockSet μ b).card

/-- The number `|μ|` of blocks of `μ`. -/
def numBlocks (μ : Setoid (Fin n)) : ℕ := Fintype.card (Quotient μ)

/-- The number of `ℓ`-blocks (blocks of size `ℓ`) of `μ`; for `ℓ = 1` the number of
singletons. -/
def numBlocksOfSize (μ : Setoid (Fin n)) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun b : Quotient μ => blockSize μ b = ℓ).card

/-- `z↑μ ∈ ℤ_q^n`, `(z↑μ)_i = z_B` for the block `B ∋ i` (Eq. (4.1)). -/
def liftZ (μ : Setoid (Fin n)) (z : Quotient μ → ZMod q) : Inp n q :=
  fun i => z (blk μ i)

/-- `x` agrees to `μ`: `x_i = x_j` iff `i, j` lie in the same block (p. 25). -/
def Agrees (μ : Setoid (Fin n)) (x : Inp n q) : Prop :=
  ∀ i j, x i = x j ↔ blk μ i = blk μ j

/-- The index type `{(μ, z) : μ ∈ M, z ∈ ℤ_q^μ}` of the relaxed register `Y` (Section 4.2). -/
abbrev RelaxedIdx {M : Type*} (part : M → Setoid (Fin n)) (q : ℕ) : Type _ :=
  Σ μ : M, (Quotient (part μ) → ZMod q)

/-- The index type `{(μ, y) : μ ∈ M, y agrees to μ}` of the strict problem. -/
abbrev StrictIdx {M : Type*} (part : M → Setoid (Fin n)) (q : ℕ) : Type _ :=
  Σ μ : M, {y : Inp n q // Agrees (part μ) y}

/-- The relaxed Equal Element Problem (Definition 4.3, average case): `μ` is drawn from
`(p_μ)`, then `z ∈ ℤ_q^μ` uniformly, and the input is `(μ, z↑μ)`; so
`p_{μ, z↑μ} = p_μ / q^{|μ|}`. -/
def relaxedProblem {M R : Type*} (part : M → Setoid (Fin n)) (pM : M → ℝ)
    (correct : M → R → Prop) : HiddenProblem n q M (RelaxedIdx part q) R where
  typ := fun j => j.1
  str := fun j => liftZ (part j.1) j.2
  prob := fun j => pM j.1 / (q : ℝ) ^ numBlocks (part j.1)
  correct := correct

/-- The strict Equal Element Problem (Definition 4.2, average case): `μ` is drawn from
`(p_μ)`, then `y` uniformly among the strings agreeing to `μ`; `p_{μ,y} = p_μ / |Y_μ|`. -/
def strictProblem {M R : Type*} (part : M → Setoid (Fin n)) (pM : M → ℝ)
    (correct : M → R → Prop) : HiddenProblem n q M (StrictIdx part q) R where
  typ := fun j => j.1
  str := fun j => j.2.1
  prob := fun j => pM j.1 / (Fintype.card {y : Inp n q // Agrees (part j.1) y} : ℝ)
  correct := correct

/-- `τ ∈ ℤ_q^μ` induced by `σ ∈ ℤ_q^n`: `τ(B) = Σ_{i ∈ B} σ(i)` (Eq. (4.6)). -/
def tauOf (μ : Setoid (Fin n)) (σ : Inp n q) : Quotient μ → ZMod q :=
  fun b => ∑ i ∈ blockSet μ b, σ i

/-- The support of `τ ∈ ℤ_q^μ` (the blocks where `τ` is non-zero); `|τ|` is its size. -/
def suppB (μ : Setoid (Fin n)) (τ : Quotient μ → ZMod q) : Finset (Quotient μ) :=
  Finset.univ.filter fun b => τ b ≠ 0

/-- `S[μ, τ] = {σ ∈ ℤ_q^n : Σ_{i∈B} σ(i) = τ(B) for all B ∈ μ}` (p. 27). -/
def Sset (μ : Setoid (Fin n)) (τ : Quotient μ → ZMod q) : Finset (Inp n q) :=
  Finset.univ.filter fun σ => tauOf μ σ = τ

/-- `S^△[μ, τ] = {σ ∈ S[μ, τ] : supp(σ) ∈ 𝓛}` for `𝓛 = L^△_μ` (p. 27). -/
def SsetL (μ : Setoid (Fin n)) (𝓛 : Set (Finset (Fin n))) (τ : Quotient μ → ZMod q) :
    Finset (Inp n q) :=
  Finset.univ.filter fun σ => tauOf μ σ = τ ∧ supp σ ∈ 𝓛

/-- The Fourier basis vector `|μ, τ̂⟩_Y = |μ⟩ ⊗ ⊗_{B ∈ μ} |τ(B)^⟩_{Y_B}
= q^{-|μ|/2} Σ_{z ∈ ℤ_q^μ} ω_q^{Σ_B τ(B) z_B} |μ, z⟩` of `Y_μ` (Eq. (4.4)). -/
def relaxedFourier {M : Type*} [DecidableEq M] (part : M → Setoid (Fin n)) (μ : M)
    (τ : Quotient (part μ) → ZMod q) : EuclideanSpace ℂ (RelaxedIdx part q) :=
  ∑ z : Quotient (part μ) → ZMod q,
    (((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) * zeta q (∑ b, τ b * z b) : ℂ) •
      EuclideanSpace.single (⟨μ, z⟩ : RelaxedIdx part q) (1 : ℂ)

/-- The action of a permutation `π ∈ S_n` on partitions: `π(μ) = {π(B) : B ∈ μ}`
(Definition 5.1), i.e. `i ~_{π(μ)} j ⇔ π⁻¹ i ~_μ π⁻¹ j`. -/
def permPart (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) : Setoid (Fin n) :=
  Setoid.comap π.symm μ

/-- The orbit `{π(μ) : π ∈ S_n}` of a partition (Definition 5.1, Point 1). -/
def orbit (μ : Setoid (Fin n)) : Finset (Setoid (Fin n)) :=
  Finset.univ.image fun π : Equiv.Perm (Fin n) => permPart π μ

/-- The relaxed problem on a collection `Mc` of types with the uniform distribution
`p_μ = 1/|Mc|` (Definition 5.1, Point 2). -/
def relaxedUniform {Ty R : Type*} (Mc : Finset Ty) (part : Ty → Setoid (Fin n))
    (correct : Ty → R → Prop) :
    HiddenProblem n q Mc (RelaxedIdx (fun μ : Mc => part μ.1) q) R :=
  relaxedProblem (fun μ : Mc => part μ.1) (fun _ => 1 / (Mc.card : ℝ))
    (fun μ ρ => correct μ.1 ρ)

/-- The strict problem on a collection `Mc` of types with the uniform distribution. -/
def strictUniform {Ty R : Type*} (Mc : Finset Ty) (part : Ty → Setoid (Fin n))
    (correct : Ty → R → Prop) :
    HiddenProblem n q Mc (StrictIdx (fun μ : Mc => part μ.1) q) R :=
  strictProblem (fun μ : Mc => part μ.1) (fun _ => 1 / (Mc.card : ℝ))
    (fun μ ρ => correct μ.1 ρ)

/-- The responses of finding `k` equal elements: the `k`-subsets of `[n]` (Definition 4.7). -/
abbrev KSub (n k : ℕ) : Type := {ρ : Finset (Fin n) // ρ.card = k}

/-- `ρ ∈ R_μ` iff `ρ` is a subset of a block of `μ` (Definition 4.7). -/
def kEqCorrect (k : ℕ) (μ : Setoid (Fin n)) (ρ : KSub n k) : Prop :=
  ∃ b : Quotient μ, ∀ i ∈ ρ.1, blk μ i = b

/-- The knowledge system of finding `k` equal elements: `L⁺_μ` consists of the `S ⊆ [n]` with
`|S ∩ B| ≥ k` for some block `B ∈ μ` (Definition 4.7). -/
def kEqL (k : ℕ) (μ : Setoid (Fin n)) : Set (Finset (Fin n)) :=
  {S | ∃ b : Quotient μ, k ≤ (S.filter fun i => blk μ i = b).card}

/-- `μ` contains exactly one `k`-block, and all other blocks are smaller (Definition 4.8). -/
def IsKDistinctPart (k : ℕ) (μ : Setoid (Fin n)) : Prop :=
  ∃ b : Quotient μ, blockSize μ b = k ∧ ∀ b' : Quotient μ, b' ≠ b → blockSize μ b' < k

/-- The knowledge system `μ ↦ L⁺_μ` of finding `k` equal elements on a collection `Mc` of
partitions (Definition 4.7). -/
def kEqKS (k : ℕ) (Mc : Finset (Setoid (Fin n))) : Mc → Set (Finset (Fin n)) :=
  fun μ => kEqL k μ.1

/-- Finding `k` equal elements, relaxed version, on the orbit `M` of a partition `μ₀` with the
uniform distribution (Definitions 4.3, 4.7, 5.1): responses are the `k`-subsets of `[n]`. -/
def kEqOrbit (k : ℕ) (μ₀ : Setoid (Fin n)) :
    HiddenProblem n q (orbit μ₀) (RelaxedIdx (fun μ : orbit μ₀ => μ.1) q) (KSub n k) :=
  relaxedUniform (orbit μ₀) id (kEqCorrect k)

/-- Finding `k` equal elements, strict version, on the orbit of a partition `μ₀` with the
uniform distribution (Definitions 4.2, 4.7, 5.1). -/
def kEqOrbitStrict (k : ℕ) (μ₀ : Setoid (Fin n)) :
    HiddenProblem n q (orbit μ₀) (StrictIdx (fun μ : orbit μ₀ => μ.1) q) (KSub n k) :=
  strictUniform (orbit μ₀) id (kEqCorrect k)

end KDistinctLB


