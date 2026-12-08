-- Prove2me | Definitions.hex_54.hex_92.Def_AntiSymCheap_Basic
-- name    : AntiSymCheap_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:37.73692+00:00
-- url     : https://prove2.me/theorems/5492b31b-3c15-5756-890f-53fd82e184ff
-- title:
--   Permutation operators $P_\sigma$, anti-symmetric projectors $\Pi^S_{\rm anti}$, $\Pi^k_{\rm anti}$, $A_{S,j}$, $B_S$, $T(R)$, tensor powers, spectral decompositions and reduced states
-- statement:
--   Operators on $n$ qudits of dimension $d$ are complex matrices indexed by $[d]^n$ (qudits $0$-based).
--
--   - $P_\sigma$ (Eq. (1)): the published `tensorPermutation`, $|x\rangle\mapsto|x\circ\sigma^{-1}\rangle$; $P_{(i,j)}$ the transposition.
--   - $\Pi^S_{\rm anti}=\frac1{|S|!}\sum_{\sigma}\operatorname{sgn}(\sigma)P_\sigma$, the sum over permutations fixing every qudit outside $S$ (Eq. (3), p. 8); $\Pi^k_{\rm anti}=\Pi^{\{0,\dots,k-1\}}_{\rm anti}$, the first $k$ qudits (Eq. (2)).
--   - $A_{S,j}=\frac1{|S|+1}(1-\sum_{s\in S}P_{(s,j)})$ (Eq. (7)) and $B_S=\frac1{n-|S|}\sum_{j\notin S}A_{S,j}$ (Eq. (49)); $T(R)=\sum_{i<j\in R}P_{(i,j)}$ (Eq. (52)).
--   - $\rho^{\otimes n}$, product vectors $|\varphi_1\rangle\otimes\cdots\otimes|\varphi_r\rangle$, and spectral decompositions $\rho=\sum_{i=1}^r\lambda_i|\varphi_i\rangle\langle\varphi_i|$ (orthonormal $\varphi_i$, $\lambda_i>0$; Eq. (29)) with $\lambda_{\min}=\min_i\lambda_i$.
--   - The target $\Pi^r_{\rm anti}(|\varphi_1\rangle\otimes\cdots\otimes|\varphi_r\rangle)$ (Eq. (30)) and the rank-one projector $|v\rangle\langle v|/\langle v|v\rangle$.
--   - Partial traces: the reduced operator on a set $S$ of qudits listed in increasing order, on one qudit, and the $k$-qudit output $\sum_{|S|=k}\operatorname{Tr}_{S^c}Y(S)$ of a classical-quantum register state $Y$.
--
--   **Formalization Note** $B_S$ and $\Pi^k_{\rm anti}$ are used only for $|S|<n$ and $k\le n$, where the formulas are the paper's. $\lambda_{\min}$ is a hypothesis-carrying number (`IsMinOf`) rather than a function, so it has no junk value.
-- source:
--   arXiv:2610.06737v1, §2, pp. 6-8, Eqs. (1)-(4), (7); Lemma 9, p. 16; Lemma 12, p. 18, Eqs. (49), (52); Theorem 5, p. 12, Eqs. (29)-(30)

import Mathlib
import Definitions.hex_25.hex_20.Def_QAlgorithms_Defs_TensorPermutationRepresentations

/-!
# Anti-symmetrization is cheap and useful — basic objects

Bene Watts, Bostanci, Caro, Grier, Liu, Mahajan, *Anti-symmetrization is cheap and useful*,
arXiv:2610.06737v1, §2 (pp. 6-8, Eqs. (1)-(4), (7)), Lemma 12 (p. 18, Eq. (49)),
Theorem 5 (p. 12, Eq. (29)).

`n` qudits of local dimension `d`: a vector of `(ℂ^d)^{⊗n}` is a function on the basis labels
`Fin n → Fin d` and an operator is a complex matrix indexed by them. Qudits are `0`-based: the
paper's qudit `i` is Lean's `i - 1`.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms.Schur

/-- Basis labels of `(ℂ^d)^{⊗n}`. -/
abbrev Cfg (d n : ℕ) := Fin n → Fin d

/-- Operators on `(ℂ^d)^{⊗n}`. -/
abbrev Op (d n : ℕ) := Matrix (Cfg d n) (Cfg d n) ℂ

/-- Vectors of `(ℂ^d)^{⊗n}`. -/
abbrev Vec (d n : ℕ) := Cfg d n → ℂ

/-- Eq. (1), p. 6: `P_σ(|ψ_1⟩⊗⋯⊗|ψ_n⟩) = |ψ_{σ⁻¹(1)}⟩⊗⋯⊗|ψ_{σ⁻¹(n)}⟩`, the published
`tensorPermutation` (`|x⟩ ↦ |x ∘ σ⁻¹⟩`). -/
def permOp (d n : ℕ) (σ : Equiv.Perm (Fin n)) : Op d n := tensorPermutation d n σ

/-- The transposition operator `P_{(i,j)}`. -/
def transOp (d n : ℕ) (i j : Fin n) : Op d n := permOp d n (Equiv.swap i j)

/-- The permutations of `Fin n` fixing every point outside `S` (the symmetric group on `S`,
embedded in `S_n`; Eq. (2), p. 6, and Eq. (85), p. 24). -/
def fixingOutside {n : ℕ} (S : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ i, i ∉ S → σ i = i

/-- The sign of a permutation as a complex number. -/
def signC {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- Eq. (3), p. 7, and p. 8: `Π^S_anti = (1/|S|!) Σ_{σ ∈ S_S} sgn(σ) P_σ`, the anti-symmetric
subspace projector on the qudits in `S` (identity on the others). -/
def antiProjOn (d : ℕ) {n : ℕ} (S : Finset (Fin n)) : Op d n :=
  ((S.card.factorial : ℂ)⁻¹) • ∑ σ ∈ fixingOutside S, signC σ • permOp d n σ

/-- The first `k` qudits `{0, …, k-1}` (the paper's `{1, …, k}`). -/
def firstK (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

/-- Eq. (3), p. 7: `Π^k_anti`, the anti-symmetric projector on the first `k` of `n` qudits
(used for `k ≤ n`). -/
def antiProj (d n k : ℕ) : Op d n := antiProjOn d (firstK n k)

/-- Eq. (7), p. 8: `A_{S,j} = (1/(|S|+1)) (1 − Σ_{s ∈ S} P_{(s,j)})` (used for `j ∉ S`). -/
def growthOp (d : ℕ) {n : ℕ} (S : Finset (Fin n)) (j : Fin n) : Op d n :=
  ((S.card + 1 : ℂ)⁻¹) • (1 - ∑ s ∈ S, transOp d n s j)

/-- Eq. (49), p. 18: `B_S = (1/(n − |S|)) Σ_{j ∈ [n] ∖ S} A_{S,j}` (used for `|S| < n`). -/
def avgGrowthOp (d : ℕ) {n : ℕ} (S : Finset (Fin n)) : Op d n :=
  (((n - S.card : ℕ) : ℂ)⁻¹) • ∑ j ∈ Finset.univ \ S, growthOp d S j

/-- Lemma 9, p. 16, and Eq. (52), p. 18: `T(R) = Σ_{i,j ∈ R, i<j} P_{(i,j)}`. -/
def transpositionSum (d : ℕ) {n : ℕ} (R : Finset (Fin n)) : Op d n :=
  ∑ i ∈ R, ∑ j ∈ R, if i < j then transOp d n i j else 0

/-- `ρ^{⊗n}` for a `d × d` matrix `ρ`. -/
def tensorPow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : Op d n :=
  Matrix.of fun x y => ∏ i, ρ (x i) (y i)

/-- The product vector `|φ_1⟩ ⊗ ⋯ ⊗ |φ_r⟩`. -/
def prodVec {d r : ℕ} (φ : Fin r → Fin d → ℂ) : Vec d r := fun x => ∏ i, φ i (x i)

/-- Eqs. (29), (37), p. 12, 14: `ρ = Σ_{i=1}^r λ_i |φ_i⟩⟨φ_i|` is a spectral decomposition with
positive eigenvalues `λ_i` and orthonormal `φ_i` (so `r = rank ρ` and the `λ_i` are its non-zero
eigenvalues, with multiplicity). -/
def IsSpectralDecomp {d r : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (lam : Fin r → ℝ)
    (φ : Fin r → Fin d → ℂ) : Prop :=
  (∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0) ∧ (∀ i, 0 < lam i) ∧
    ρ = ∑ i, (lam i : ℂ) • Matrix.vecMulVec (φ i) (star (φ i))

/-- `λ_min` is the minimum of the eigenvalue list `λ_1, …, λ_r`. -/
def IsMinOf {r : ℕ} (lam : Fin r → ℝ) (lamMin : ℝ) : Prop :=
  (∀ i, lamMin ≤ lam i) ∧ ∃ i, lam i = lamMin

/-- Eqs. (30), (38): the vector `Π^r_anti (|φ_1⟩ ⊗ ⋯ ⊗ |φ_r⟩)` on `r` qudits. -/
def antiTarget {d r : ℕ} (φ : Fin r → Fin d → ℂ) : Vec d r :=
  antiProj d r r *ᵥ prodVec φ

/-- The projector `|v⟩⟨v| / ⟨v|v⟩` onto the line of `v` (the state "proportional to" `v`). -/
def rankOneProj {d r : ℕ} (v : Vec d r) : Op d r :=
  (star v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v (star v)

/-- A basis label of all `n` qudits assembled from labels `a` of the qudits in `S` (listed by
`e`) and labels `z` of the others. -/
def glue {d n k : ℕ} (S : Finset (Fin n)) (e : Fin k ≃ S) (a : Fin k → Fin d)
    (z : {i : Fin n // i ∉ S} → Fin d) : Cfg d n :=
  fun i => if h : i ∈ S then a (e.symm ⟨i, h⟩) else z ⟨i, h⟩

/-- The reduced operator on the qudits of `S`, listed in increasing order, after tracing out the
other qudits. -/
def reduceTo {d n : ℕ} (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) (X : Op d n) : Op d k :=
  let e : Fin k ≃ S := (S.orderIsoOfFin hk).toEquiv
  Matrix.of fun a b => ∑ z, X (glue S e a z) (glue S e b z)

/-- The reduced operator on the single qudit `q`. -/
def keepQudit {d n : ℕ} (q : Fin n) (X : Op d n) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.reindex (Equiv.funUnique (Fin 1) (Fin d)) (Equiv.funUnique (Fin 1) (Fin d))
    (reduceTo {q} 1 (Finset.card_singleton q) X)

/-- The `k`-qudit output of a classical-quantum register state `Y` whose classical part is the
set `S` of qudits in the output register: `Σ_{|S| = k} Tr_{S^c}[Y(S)]`, the output qudits in
increasing order. -/
def outputOn {d n : ℕ} (k : ℕ) (Y : Finset (Fin n) → Op d n) : Op d k :=
  ∑ S, if hk : S.card = k then reduceTo S k hk (Y S) else 0

end AntiSymCheap


