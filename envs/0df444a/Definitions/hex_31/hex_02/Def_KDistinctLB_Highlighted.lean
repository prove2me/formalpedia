-- Prove2me | Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
-- name    : KDistinctLB_Highlighted
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:56.053584+00:00
-- url     : https://prove2.me/theorems/31028192-30c9-5e56-823f-7be2bfdbf887
-- title:
--   Highlighted partitions, splitting, the collections $M_\ell$, $M_{\circ\ell}$ of Section 6.1 and the query profile $\Xi$
-- statement:
--   1. A **highlighted partition** is a partition with one distinguished block $B$; its knowledge system is $L^+_\mu=\{S:B\subseteq S\}$ (Definition 6.1). $\mathbb Z_q^\mu$, $\Upsilon_\mu$ and $S[\mu,\tau]$ are those of the underlying partition. **Unhighlighting** forgets $B$ (Definition 6.2); $S_n$ acts by $\pi(B,\mu)=(\pi(B),\pi(\mu))$.
--   2. **Splitting off** $i\in B$, $|B|\ge2$ (Definition 6.3): replace $B$ by the highlighted block $B\setminus\{i\}$ and the singleton $\{i\}$.
--   3. **Collections of Section 6.1.** Starting from $\mu_k$ (its $k$-block highlighted), $\mu_\ell$ replaces the $k$-block by a highlighted $\ell$-block and $k-\ell$ singletons; $M_\ell$ is the orbit of $\mu_\ell$ and $M_{\circ\ell}$ the orbit of the unhighlighted $\mu_\ell$, all uniformly distributed, so that $\Upsilon^\triangle_\ell=|M_\ell|^{-1/2}\bigoplus_{\mu\in M_\ell}\Upsilon^\triangle_\mu$ (Eq. (6.1)) and $\Psi^\partial_\ell$ (Eq. (6.2)) are the operators of the relaxed problem on $M_\ell$.
--   4. **Query profile** (Definition 6.11): $\Xi$ is the orthogonal projector of $\mathcal Y\otimes\mathcal I$ onto the span of $|\mu,\hat\tau\rangle|i\rangle$ with $i$ in the highlighted block of $\mu$ (extended by the identity on $\mathcal C\otimes\mathcal W$).
--   5. The **setting of Section 6.1**: $\mu_k$ has a $k$-block, all its other blocks are smaller, and it has at least $c_0n$ blocks of size $\ell$ for every $\ell\in[k-1]$.
--
--   **Formalization Note** A highlighted partition is a pair (partition, block); `IsHighlighted` says the second component is a block. The element split off at each step of the hierarchy is the largest element of the highlighted block; the orbits do not depend on this choice. Since the $|\mu,\hat\tau\rangle$ span $\mathcal Y_\mu$, $\Xi$ is the diagonal projector onto the $|\mu,z\rangle|i\rangle$ with $i$ in the highlighted block.
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, pp. 34–36, Definitions 6.1–6.3, Section 6.1, Eqs. (6.1)–(6.2); p. 41, Definition 6.11

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

/-!
# Highlighted partitions, splitting, the collections of Section 6.1 and the query profile `Ξ`
(Belovs, Section 6)

A. Belovs, *Tight Quantum Lower Bound for k-Distinctness*, arXiv:2604.05133v2,
Definition 6.1 (p. 34), Definition 6.2 and the `S_n` action (p. 35), Definition 6.3 (p. 35),
the collections `M_k, …, M_1`, `M_{∘(k-1)}, …, M_{∘1}` and Eqs. (6.1)–(6.2) (pp. 34–36),
Definition 6.11 (p. 41).

Conventions.
* A highlighted partition is a pair `(μ, B)` of a partition `μ` and its highlighted block `B`
  (the paper's `(B₁, {B₂, …, B_m})`); `IsHighlighted` says that `B` is a block of `μ`.
* `ℤ_q^μ`, `Υ_μ` and `S[μ,τ]` of a highlighted partition are those of the underlying
  partition; its knowledge system is `L⁺_μ = {S : B ⊆ S}` (Definition 6.1).
-/

noncomputable section

open Classical

namespace KDistinctLB

variable {n q : ℕ} [NeZero q]

/-- A highlighted partition `(μ, B)`: a partition `μ` of `[n]` with highlighted block `B`. -/
abbrev HPart (n : ℕ) : Type := Setoid (Fin n) × Finset (Fin n)

/-- `B` is a block of `μ`. -/
def IsBlock (μ : Setoid (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∃ b : Quotient μ, B = blockSet μ b

/-- `h = (μ, B)` is a highlighted partition: its highlighted set `B` is a block of `μ`. -/
def IsHighlighted (h : HPart n) : Prop := IsBlock h.1 h.2

/-- The knowledge system of highlighted partitions: `L⁺_μ` = supersets of the highlighted block
(Definition 6.1). -/
def hlL (h : HPart n) : Set (Finset (Fin n)) := {S | h.2 ⊆ S}

/-- Unhighlighting `(B₁, {B₂,…,B_m}) ↦ {B₁, …, B_m}` (Definition 6.2). -/
def unhighlight (h : HPart n) : Setoid (Fin n) := h.1

/-- The action of `π ∈ S_n` on highlighted partitions, `π(μ, B) = (π(μ), π(B))` (p. 35). -/
def permHPart (π : Equiv.Perm (Fin n)) (h : HPart n) : HPart n :=
  (permPart π h.1, h.2.map π.toEmbedding)

/-- The orbit of a highlighted partition under `S_n`. -/
def horbit (h : HPart n) : Finset (HPart n) :=
  Finset.univ.image fun π : Equiv.Perm (Fin n) => permHPart π h

/-- The partition obtained from `μ` by splitting `i` off its block: `j ~ j'` iff `j ~_μ j'` and
(`j = i ⇔ j' = i`). -/
def splitSetoid (μ : Setoid (Fin n)) (i : Fin n) : Setoid (Fin n) :=
  μ ⊓ Setoid.ker fun j => decide (j = i)

/-- Splitting off `i` (Definition 6.3): `(B, {B₂,…}) ↦ (B \ {i}, {{i}, B₂, …})`. -/
def splitOff (h : HPart n) (i : Fin n) : HPart n :=
  (splitSetoid h.1 i, h.2.erase i)

/-- `h₁` is obtained from `h₂` by splitting off `i`: the highlighted block `B` of `h₂` has size
at least `2`, `i ∈ B`, and `h₁ = splitOff h₂ i` (Definition 6.3). -/
def IsSplitOff (h₂ h₁ : HPart n) (i : Fin n) : Prop :=
  2 ≤ h₂.2.card ∧ i ∈ h₂.2 ∧ h₁ = splitOff h₂ i

/-- Split off the largest element of the highlighted block (a fixed choice of the element split
off; the orbits below do not depend on it). -/
def splitMax (h : HPart n) : HPart n :=
  if hne : h.2.Nonempty then splitOff h (h.2.max' hne) else h

/-- `μ_ℓ`: obtained from `μ_k = h` by splitting off `k - ℓ` elements of the highlighted block,
i.e. the highlighted `k`-block replaced by a highlighted `ℓ`-block and `k - ℓ` singletons
(Section 6.1). -/
def hier (h : HPart n) (k ℓ : ℕ) : HPart n := splitMax^[k - ℓ] h

/-- The collection `M_ℓ` = orbit of `μ_ℓ` (Section 6.1). -/
def Mcoll (h : HPart n) (k ℓ : ℕ) : Finset (HPart n) := horbit (hier h k ℓ)

/-- The collection `M_{∘ℓ}` = orbit of the unhighlighted `μ_{∘ℓ}` (Section 6.1). -/
def McollCirc (h : HPart n) (k ℓ : ℕ) : Finset (Setoid (Fin n)) :=
  orbit (unhighlight (hier h k ℓ))

/-- The relaxed problem over a collection `Mc` of highlighted partitions with distribution
`pM`; responses are subsets of `[n]`, `ρ ∈ R_μ` iff `ρ` is the highlighted block (for `M_k`
these are the `k`-subsets and `M_ρ` is as in Section 6.1). -/
def hlProblem (Mc : Finset (HPart n)) (pM : Mc → ℝ) :
    HiddenProblem n q Mc (RelaxedIdx (fun μ : Mc => μ.1.1) q) (Finset (Fin n)) :=
  relaxedProblem (fun μ : Mc => μ.1.1) pM (fun μ ρ => μ.1.2 = ρ)

/-- The relaxed problem over `Mc` with the uniform distribution; its operators are
`Υ^△_ℓ = |M_ℓ|^{-1/2} ⊕_{μ ∈ M_ℓ} Υ^△_μ` (Eq. (6.1)). -/
def hlUniform (Mc : Finset (HPart n)) :
    HiddenProblem n q Mc (RelaxedIdx (fun μ : Mc => μ.1.1) q) (Finset (Fin n)) :=
  hlProblem Mc fun _ => 1 / (Mc.card : ℝ)

/-- The knowledge system `μ ↦ L⁺_μ` on a collection of highlighted partitions. -/
def hlKS (Mc : Finset (HPart n)) : Mc → Set (Finset (Fin n)) := fun μ => hlL μ.1

/-- The relaxed problem over a collection `Mc` of (unhighlighted) partitions with the uniform
distribution (used for `M_{∘ℓ}`; responses play no role there). -/
def plainUniform (Mc : Finset (Setoid (Fin n))) :
    HiddenProblem n q Mc (RelaxedIdx (fun μ : Mc => μ.1) q) (Finset (Fin n)) :=
  relaxedUniform Mc id fun _ _ => False

/-- The query profile operator `Ξ` (Definition 6.11), extended by the identity on `C ⊗ W`:
the orthogonal projector of `Y ⊗ I` onto the span of `|μ, τ̂⟩_Y |i⟩_I` with `i` in the
highlighted block of `μ`.  For a fixed `μ` the `|μ, τ̂⟩` span `Y_μ`, so this is the span of
`|μ, z⟩_Y |i⟩_I` with `i` in the highlighted block of `μ`. -/
def Xi (Mc : Finset (HPart n)) (W : Type*) [Fintype W] [DecidableEq W] :
    Matrix (RelaxedIdx (fun μ : Mc => μ.1.1) q × Reg n q W)
      (RelaxedIdx (fun μ : Mc => μ.1.1) q × Reg n q W) ℂ :=
  Matrix.diagonal fun p => if p.2.1.1 ∈ p.1.1.1.2 then 1 else 0

/-- The setting of Section 6.1 for `k`-Distinctness: `h = (μ_k, B)` where `B` is a `k`-block of
`μ_k`, all other blocks of `μ_k` are smaller, and `μ_k` has at least `c₀ n` blocks of size `ℓ`
for every `ℓ ∈ [k-1]` (the paper's `Ω(n)`). -/
def IsKDistBase (k : ℕ) (c₀ : ℝ) (h : HPart n) : Prop :=
  IsHighlighted h ∧ h.2.card = k ∧
    (∀ b : Quotient h.1, blockSet h.1 b ≠ h.2 → blockSize h.1 b < k) ∧
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → c₀ * n ≤ numBlocksOfSize h.1 ℓ

end KDistinctLB


