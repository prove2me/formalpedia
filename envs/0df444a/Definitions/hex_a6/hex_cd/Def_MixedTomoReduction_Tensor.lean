-- Prove2me | Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor
-- name    : MixedTomoReduction_Tensor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:49.458538+00:00
-- url     : https://prove2.me/theorems/a6cd9df8-77ef-5555-9cdb-f450acb8b746
-- title:
--   Registers, partial traces, Jucys–Murphy elements, $\mathrm{SoS}(d)$ and Haar measures
-- statement:
--   This module fixes the multi-register calculus of the paper (Section 2, pp. 14–17, and Definition 1.6, p. 7). An operator on $n$ registers of $\mathbb C^d$ is a matrix indexed by words $(i_1,\dots,i_n)$; $n$ registers of $\mathbb C^d\otimes\mathbb C^r$ are ordered $A_1B_1\dots A_nB_n$. Tensor powers $X^{\otimes n}$, the permutation operators $P(\pi)|i_1\dots i_n\rangle=|i_{\pi^{-1}(1)}\dots i_{\pi^{-1}(n)}\rangle$, the symmetric projector $\Pi^{n,d}_{\mathrm{sym}}=\frac1{n!}\sum_\pi P(\pi)$, $d[n]=\binom{n+d-1}{n}$, the partial trace $\operatorname{tr}_{B_1\dots B_n}$ and the Haar measure on $U(r)$ are the published definitions of `MixedCloning.Optimal`. The module adds:
--
--   1. $X\otimes Y$ on two registers, $\mathrm{SWAP}=P((1,2))$, the operator $X_A\otimes Y_B$ on $A_1B_1\dots A_nB_n$, the single-register partial trace $\operatorname{tr}_B$ on $\mathbb C^d\otimes\mathbb C^r$, the marginal $(\psi)_{1,\dots,k}=\operatorname{tr}_{k+1\dots n}\psi$, $X\otimes Y$ for operators on $n$ and $k$ registers, and $\operatorname{tr}_{1\dots n}$ on $n+k$ registers.
--   2. The group algebra $\mathbb C[S_n]$ (products compose right to left, $(1,2)(2,3)=(1,2,3)$), its action $\sum_\pi\alpha_\pi\pi\mapsto\sum_\pi\alpha_\pi P(\pi)$ on tensors, the Jucys–Murphy elements $X_1=0$, $X_i=(1,i)+\dots+(i-1,i)$, the products $(e+X_n)\cdots(e+X_1)$, $(e+X_{m+k})\cdots(e+X_{m+1})$ and $\frac{e+X_{m+k}}{m+k}\cdots\frac{e+X_{m+1}}{m+1}$, and $\sum_{\pi\in S_n}\pi$.
--   3. The cone of sums of Hermitian squares
--   $$\mathrm{SoS}(d)=\operatorname{cone}\{X\otimes X: X\in\mathbb C^{d\times d}\text{ Hermitian}\},$$
--   the set of all finite nonnegative linear combinations of such $X\otimes X$.
--   4. The normalized Haar measure on $U(a)$ for any finite index set $a$, and the uniform (unitarily invariant) probability measure $du$ on unit vectors of $\mathbb C^a$, defined as the law of $Ue_0$ for Haar-random $U$.
--
--   These are the objects every statement of the mission is written in.
--
--   **Formalization Note** Registers are indexed from $0$ in Lean, so the paper's $X_i$ is `jm n ⟨i-1, _⟩`. Vectors are functions $a\to\mathbb C$. Operator-valued integrals are taken entrywise. On the empty index set the uniform measure on unit vectors is the zero measure (there are no unit vectors).
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, pp. 7 (Definition 1.6), 14–17 (Section 2: registers, Jucys–Murphy elements, P_d(π), SWAP, symmetric subspace, Eq. (9))

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model

/-!
# Registers, partial traces, the symmetric group algebra, `SoS(d)` and Haar measures

Pelecanos, Spilecki, Tang, Wright, *Mixed state tomography reduces to pure state tomography*,
arXiv:2511.15806v1, Section 2 (pp. 14–17) and Definition 1.6 (p. 7).

An operator on `n` registers of type `a` is a matrix indexed by words `Fin n → a`
(`MixedCloning.Optimal.Word`); `n` registers of type `a × b` are the registers `A₁B₁ … AₙBₙ`
of the paper, in that order. Tensor powers, the permutation operators `P(π)`
(`P(π)|i₁ … iₙ⟩ = |i_{π⁻¹(1)} … i_{π⁻¹(n)}⟩`), the symmetric projector `Π_sym`, `d[n]`, the
partial trace over all `B` registers and Haar measure on `U(r)` are the published definitions of
`Definitions.Def_MixedCloning_Optimal_Model`.
-/

noncomputable section

namespace MixedTomoReduction

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Operators on registers -/

/-- `X ⊗ Y` on two registers `1, 2` (p. 14). -/
def tensor2 {a : Type} (X Y : Op a) : Op (Word a 2) :=
  fun i j => X (i 0) (j 0) * Y (i 1) (j 1)

/-- `SWAP = P((1,2))` on two registers (p. 15). -/
def swapOp (a : Type) : Op (Word a 2) :=
  permMatrix 2 (Equiv.swap 0 1)

/-- The operator `X_A ⊗ Y_B` on the registers `A₁B₁ … AₙBₙ`, where `X` acts on `A₁ … Aₙ` and `Y`
on `B₁ … Bₙ` (p. 15, before Proposition 2.3). -/
def pairOp {a b : Type} {n : ℕ} (X : Op (Word a n)) (Y : Op (Word b n)) : Op (Word (a × b) n) :=
  fun i j => X (fun t => (i t).1) (fun t => (j t).1) * Y (fun t => (i t).2) (fun t => (j t).2)

/-- Single-register partial trace `tr_B` on `A ⊗ B`. -/
def traceB1 {a b : Type} [Fintype b] (X : Op (a × b)) : Op a :=
  fun i j => ∑ z : b, X (i, z) (j, z)

/-- The word whose first `k` letters are `i` and whose last `n - k` letters are `z` (used only for
`k ≤ n`). -/
def joinAt {a : Type} {n : ℕ} (k : ℕ) (i : Word a k) (z : Word a (n - k)) : Word a n :=
  fun t => if h : t.val < k then i ⟨t.val, h⟩ else z ⟨t.val - k, by have := t.isLt; omega⟩

/-- The marginal `(ψ)_{1,…,k} = tr_{k+1 … n}(ψ)` on the first `k` registers (p. 14 notation;
`(ψ)_1`, `(ψ)_{1,2}` of Lemmas 5.7–5.8). Meaningful for `k ≤ n`. -/
def marginal {a : Type} [Fintype a] {n : ℕ} (k : ℕ) (X : Op (Word a n)) : Op (Word a k) :=
  fun i j => ∑ z : Word a (n - k), X (joinAt k i z) (joinAt k j z)

/-- An operator on one register, read as an operator on `a`. -/
def ofOne {a : Type} (X : Op (Word a 1)) : Op a :=
  fun i j => X (fun _ => i) (fun _ => j)

/-- `(ψ)_1 = tr_{2 … n}(ψ)` as an operator on `a`. -/
def marginal1 {a : Type} [Fintype a] {n : ℕ} (X : Op (Word a n)) : Op a :=
  ofOne (marginal 1 X)

/-- `X ⊗ Y` where `X` acts on the first `n` registers and `Y` on the last `k`. -/
def tensorAppend {a : Type} {n k : ℕ} (X : Op (Word a n)) (Y : Op (Word a k)) :
    Op (Word a (n + k)) :=
  fun i j => X (fun t => i (Fin.castAdd k t)) (fun t => j (Fin.castAdd k t)) *
    Y (fun t => i (Fin.natAdd n t)) (fun t => j (Fin.natAdd n t))

/-- `tr_{1 … n}(X)` for an operator on `n + k` registers: trace out the first `n`. -/
def traceFirst {a : Type} [Fintype a] (n k : ℕ) (X : Op (Word a (n + k))) : Op (Word a k) :=
  fun i j => ∑ z : Word a n, X (Fin.append z i) (Fin.append z j)

/-- The product operator `F₁ ⊗ ⋯ ⊗ Fₙ` on `n` registers. -/
def prodOp {a : Type} {n : ℕ} (F : Fin n → Op a) : Op (Word a n) :=
  fun i j => ∏ t, F t (i t) (j t)

/-! ### The symmetric group algebra and the Jucys–Murphy elements (pp. 14–15) -/

/-- The group algebra `ℂ[Sₙ]`; its product is the product of permutations, which composes right to
left (`(1,2)(2,3) = (1,2,3)`, p. 14). -/
abbrev SymAlg (n : ℕ) := MonoidAlgebra ℂ (Equiv.Perm (Fin n))

/-- The permutation `π` as an element of `ℂ[Sₙ]`. -/
def perm {n : ℕ} (π : Equiv.Perm (Fin n)) : SymAlg n := MonoidAlgebra.of ℂ _ π

/-- The transposition `(i, j)` as an element of `ℂ[Sₙ]` (registers indexed from `0`). -/
def transp {n : ℕ} (i j : Fin n) : SymAlg n := perm (Equiv.swap i j)

/-- An element `Σ_π α_π π` of `ℂ[Sₙ]` acting on `n` registers as `Σ_π α_π P(π)` (p. 15: "we may
sometimes even drop the notation `P(·)` altogether"). -/
def permAction {a : Type} {n : ℕ} (x : SymAlg n) : Op (Word a n) :=
  ∑ g : Equiv.Perm (Fin n), x.coeff g • permMatrix (a := a) n g

/-- The Jucys–Murphy element `X_i = (1,i) + ⋯ + (i−1,i)` (p. 15), with `X_1 = 0`. Here the
register `i` of the paper is `i.val + 1`. -/
def jm (n : ℕ) (i : Fin n) : SymAlg n :=
  ∑ j ∈ Finset.univ.filter (· < i), transp j i

/-- `(e + Xₙ)(e + X_{n−1}) ⋯ (e + X₁)` in `ℂ[Sₙ]` (Proposition 2.2), the leftmost factor first. -/
def jmProduct (n : ℕ) : SymAlg n :=
  (List.ofFn fun k : Fin n => 1 + jm n (Fin.rev k)).prod

/-- `Σ_{π ∈ Sₙ} π` in `ℂ[Sₙ]`. -/
def symSum (n : ℕ) : SymAlg n := ∑ π : Equiv.Perm (Fin n), perm π

/-- `(e + X_{m+k})(e + X_{m+k−1}) ⋯ (e + X_{m+1})` in `ℂ[S_{m+k}]` (Lemma 5.4, with `m = n`). -/
def jmUpper (m k : ℕ) : SymAlg (m + k) :=
  (List.ofFn fun j : Fin k =>
    1 + jm (m + k) ⟨m + k - 1 - j.val, by have := j.isLt; omega⟩).prod

/-- `((e + X_{m+k})/(m+k)) ⋯ ((e + X_{m+1})/(m+1))` in `ℂ[S_{m+k}]` (Proposition 2.6, with
`n = m + k`). -/
def jmUpperScaled (m k : ℕ) : SymAlg (m + k) :=
  (List.ofFn fun j : Fin k =>
    ((m + k - j.val : ℕ) : ℂ)⁻¹ •
      (1 + jm (m + k) ⟨m + k - 1 - j.val, by have := j.isLt; omega⟩)).prod

/-! ### The cone of sums of Hermitian squares (Definition 1.6, p. 7) -/

/-- `SoS(d) = cone({X ⊗ X : X ∈ ℂ^{d×d} Hermitian})`: the set of all finite nonnegative linear
combinations of `X ⊗ X`, `X` Hermitian, as operators on two registers. -/
def SoS (a : Type) [Fintype a] : Set (Op (Word a 2)) :=
  {M | ∃ (N : ℕ) (w : Fin N → ℝ) (X : Fin N → Op a),
    (∀ k, 0 ≤ w k ∧ (X k).IsHermitian) ∧ M = ∑ k, (w k : ℂ) • tensor2 (X k) (X k)}

/-! ### Haar measure on `U(a)` and the uniform measure on unit vectors -/

instance unitaryContinuousInv (a : Type) [Fintype a] [DecidableEq a] :
    ContinuousInv (Matrix.unitaryGroup a ℂ) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

instance unitaryTopologicalGroup (a : Type) [Fintype a] [DecidableEq a] :
    IsTopologicalGroup (Matrix.unitaryGroup a ℂ) where

instance unitaryMeasurableSpace (a : Type) [Fintype a] [DecidableEq a] :
    MeasurableSpace (Matrix.unitaryGroup a ℂ) := borel _

instance unitaryBorelSpace (a : Type) [Fintype a] [DecidableEq a] :
    BorelSpace (Matrix.unitaryGroup a ℂ) := ⟨rfl⟩

open scoped Matrix.Norms.Elementwise in
instance unitaryCompactSpace (a : Type) [Fintype a] [DecidableEq a] :
    CompactSpace (Matrix.unitaryGroup a ℂ) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed (unitary (Matrix a a ℂ) : Set (Matrix a a ℂ)) := isClosed_unitary
  apply (isCompact_closedBall (0 : Matrix a a ℂ) 1).of_isClosed_subset hc
  intro U hU
  simpa [Metric.mem_closedBall, dist_zero_right] using entrywise_sup_norm_bound_of_unitary hU

/-- The normalized Haar probability measure on the unitary group `U(a)` (`U(d)` when `a = Fin d`). -/
def haarU (a : Type) [Fintype a] [DecidableEq a] : Measure (Matrix.unitaryGroup a ℂ) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance haarU_isProbability (a : Type) [Fintype a] [DecidableEq a] :
    IsProbabilityMeasure (haarU a) :=
  ⟨Measure.haarMeasure_self⟩

/-- `U ↦ U·e₀` is continuous. -/
theorem continuous_orbit (a : Type) [Fintype a] [DecidableEq a] (v : a → ℂ) :
    Continuous fun U : Matrix.unitaryGroup a ℂ => (U : Matrix a a ℂ) *ᵥ v :=
  Continuous.matrix_mulVec (continuous_subtype_val) continuous_const

open Classical in
/-- `du`, `E_{|u⟩ ∼ Haar}` (pp. 6, 17): the unitarily invariant probability measure on unit vectors
of `ℂ^a`, the law of `U e₀` for `U` Haar-distributed on `U(a)` and a fixed basis vector `e₀`.
Vectors are functions `a → ℂ`. (For the empty index type, which has no unit vector, it is the
zero measure.) -/
def uniformPure (a : Type) [Fintype a] [DecidableEq a] : Measure (a → ℂ) :=
  if h : Nonempty a then
    (haarU a).map fun U : Matrix.unitaryGroup a ℂ =>
      (U : Matrix a a ℂ) *ᵥ Pi.single (@Classical.arbitrary a h) 1
  else 0

/-- Entrywise integral of an operator-valued function, `∫ F(x) dμ(x)`. -/
def opIntegral {α a : Type} [MeasurableSpace α] (μ : Measure α) (F : α → Op a) : Op a :=
  fun i j => ∫ x, F x i j ∂μ

/-- `d[n] = dim ∨ⁿℂᵈ = binom(n+d−1, n)` (p. 17), with `d = |a|`. -/
abbrev symDim (a : Type) [Fintype a] (n : ℕ) : ℕ := symDimension (Fintype.card a) n

end MixedTomoReduction


