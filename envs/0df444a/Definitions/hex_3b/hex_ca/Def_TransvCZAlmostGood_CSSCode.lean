-- Prove2me | Definitions.hex_3b.hex_ca.Def_TransvCZAlmostGood_CSSCode
-- name    : TransvCZAlmostGood_CSSCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:03.639038+00:00
-- url     : https://prove2.me/theorems/3bcaadf4-6b95-591a-b55b-2ca58562dcb4
-- title:
--   Qubit CSS codes, parameters, soundness, and transversal logical multi-controlled-Z gates
-- statement:
--   A **CSS code** is given by three consecutive terms $C^{i-1}\xrightarrow{\delta_{i-1}}C^i\xrightarrow{\delta_i}C^{i+1}$ of a cochain complex, with $\delta_i=H_Z$, $\delta_{i-1}=H_X^T$ and $H_XH_Z^T=0$; complexes over $\mathbb F_q$ are regarded as $\mathbb F_2$-spaces by restriction of scalars, so a code is a pair of binary parity-check matrices on $n=\dim_{\mathbb F_2}C^i$ qubits. The number of logical qubits is $k=\dim H^i$, the distance $d=\min\{d_X,d_Z\}$ with
--   $$d_X=\min_{x\in\ker\delta_i\setminus\operatorname{im}\delta_{i-1}}|x|,\qquad d_Z=\min_{z\in\ker\partial_i\setminus\operatorname{im}\partial_{i+1}}|z|,$$
--   and the soundness $\rho=\min\{\rho_X,\rho_Z\}$ with $\rho_X=\min_{x\notin\ker\delta_i}\frac{|\delta_ix|}{\dim C^{i+1}}\cdot\frac{\dim C^i}{\operatorname{dist}(x,\ker\delta_i)}$ and $\rho_Z$ analogously.
--
--   $r$ code blocks **support a nontrivial transversal logical $C^{r-1}Z$ gate** if there is a set of $C^{r-1}Z$ gates, each acting on one qubit of each block, every qubit in at most one gate, whose product $|z\rangle\mapsto(-1)^{\sum_g\prod_iz_i(g_i)}|z\rangle$ preserves the joint code space (spanned by the coset states $\sum_{y_i\in\operatorname{im}\delta_{i-1}}|x_1+y_1,\dots,x_r+y_r\rangle$, $x_i\in\ker\delta_i$) and does not act on it as a multiple of the identity.
--
--   The family predicates collect the parameters of Theorem 1.1: infinitely many $r$-tuples of blocks with $N$ total qubits ($N$ unbounded), each block of at least $cN$ qubits, $\Theta(N)$ logical qubits in total, every block of distance $\Theta(N/(\log N)^a)$ (and, for qLTCs, soundness $\Theta(1/(\log N)^a)$), parity checks of bounded row and column weight, and a nontrivial transversal logical $C^{r-1}Z$.
--
--   **Formalization Note** $d\ge D$ and $d\le D$ (and likewise for $\rho$) are stated as "every nontrivial logical has weight $\ge D$" and "some nontrivial logical has weight $\le D$", which is how $\min$ over a possibly empty set is compared with a bound.
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Definitions 2.13–2.14, eqs. (2.16)–(2.18), (2.23), pp. 6–7; Theorem 1.1, p. 2

import Mathlib

namespace TransvCZAlmostGood

open Classical Matrix

/-- A **CSS code on qubits** (Definition 2.13, Li–Li–Liu, arXiv:2604.01874v2, p. 6), given by three
consecutive terms `C^{i-1} → C^i → C^{i+1}` of a cochain complex over `𝔽₂` (the paper's complexes over
`𝔽_q`, `q = 2^s`, regarded as `𝔽₂`-spaces by restriction of scalars): `C^i = 𝔽₂^n` (the `n` physical
qubits), `δ_{i-1} = H_Xᵀ`, `δ_i = H_Z`, and `δ_i δ_{i-1} = 0`. -/
structure CSSCode where
  /-- Number of physical qubits `n = dim_{𝔽₂} C^i`. -/
  n : ℕ
  /-- `dim_{𝔽₂} C^{i-1}`: number of `X`-checks. -/
  mX : ℕ
  /-- `dim_{𝔽₂} C^{i+1}`: number of `Z`-checks. -/
  mZ : ℕ
  HX : Matrix (Fin mX) (Fin n) (ZMod 2)
  HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)
  comm : HX * HZᵀ = 0

namespace CSSCode

variable (Q : CSSCode)

/-- Hamming weight of an `𝔽₂`-vector. -/
def weight {k : ℕ} (x : Fin k → ZMod 2) : ℕ := (Finset.univ.filter fun a => x a ≠ 0).card

/-- Cocycles `ker δ_i = ker H_Z`. -/
def cocycles : Submodule (ZMod 2) (Fin Q.n → ZMod 2) := LinearMap.ker Q.HZ.mulVecLin
/-- Coboundaries `im δ_{i-1} = im H_Xᵀ`. -/
def coboundaries : Submodule (ZMod 2) (Fin Q.n → ZMod 2) := LinearMap.range Q.HXᵀ.mulVecLin
/-- Cycles `ker ∂_i = ker H_X`. -/
def cycles : Submodule (ZMod 2) (Fin Q.n → ZMod 2) := LinearMap.ker Q.HX.mulVecLin
/-- Boundaries `im ∂_{i+1} = im H_Zᵀ`. -/
def boundaries : Submodule (ZMod 2) (Fin Q.n → ZMod 2) := LinearMap.range Q.HZᵀ.mulVecLin

/-- Number of logical qubits `k = dim_{𝔽₂} H^i = dim ker δ_i - dim im δ_{i-1}` (the subtraction is
exact since `im δ_{i-1} ⊆ ker δ_i`). -/
noncomputable def numLogical : ℕ :=
  Module.finrank (ZMod 2) Q.cocycles - Module.finrank (ZMod 2) Q.coboundaries

/-- `x` represents a nontrivial `X`-type logical operator: `x ∈ ker δ_i ∖ im δ_{i-1}`. -/
def IsXLogical (x : Fin Q.n → ZMod 2) : Prop := x ∈ Q.cocycles ∧ x ∉ Q.coboundaries
/-- `z` represents a nontrivial `Z`-type logical operator: `z ∈ ker ∂_i ∖ im ∂_{i+1}`. -/
def IsZLogical (z : Fin Q.n → ZMod 2) : Prop := z ∈ Q.cycles ∧ z ∉ Q.boundaries

/-- `d ≥ D` for the distance `d = min{d_X, d_Z}` of eq. (2.17): every nontrivial logical operator has
weight at least `D`. -/
def DistAtLeast (D : ℝ) : Prop :=
  (∀ x, Q.IsXLogical x → D ≤ weight x) ∧ ∀ z, Q.IsZLogical z → D ≤ weight z

/-- `d ≤ D` for the distance `d = min{d_X, d_Z}` of eq. (2.17): some nontrivial logical operator has
weight at most `D`. -/
def DistAtMost (D : ℝ) : Prop :=
  (∃ x, Q.IsXLogical x ∧ (weight x : ℝ) ≤ D) ∨ ∃ z, Q.IsZLogical z ∧ (weight z : ℝ) ≤ D

/-- Hamming distance from `x` to a subspace `S`. -/
noncomputable def distTo (x : Fin Q.n → ZMod 2) (S : Submodule (ZMod 2) (Fin Q.n → ZMod 2)) : ℕ :=
  sInf {k | ∃ y ∈ S, weight (x - y) = k}

/-- The `X`-soundness ratio `(|δ_i x| / dim C^{i+1}) · (dim C^i / dist(x, ker δ_i))` of eq. (2.18). -/
noncomputable def soundRatioX (x : Fin Q.n → ZMod 2) : ℝ :=
  (weight (Q.HZ *ᵥ x) : ℝ) / Q.mZ * ((Q.n : ℝ) / (Q.distTo x Q.cocycles : ℝ))

/-- The `Z`-soundness ratio `(|∂_i z| / dim C^{i-1}) · (dim C^i / dist(z, ker ∂_i))` of eq. (2.18). -/
noncomputable def soundRatioZ (z : Fin Q.n → ZMod 2) : ℝ :=
  (weight (Q.HX *ᵥ z) : ℝ) / Q.mX * ((Q.n : ℝ) / (Q.distTo z Q.cycles : ℝ))

/-- `ρ ≥ R` for the soundness `ρ = min{ρ_X, ρ_Z}` of eq. (2.18): every ratio is at least `R`. -/
def SoundAtLeast (R : ℝ) : Prop :=
  (∀ x, x ∉ Q.cocycles → R ≤ Q.soundRatioX x) ∧ ∀ z, z ∉ Q.cycles → R ≤ Q.soundRatioZ z

/-- `ρ ≤ R` for the soundness `ρ = min{ρ_X, ρ_Z}` of eq. (2.18): some ratio is at most `R`. -/
def SoundAtMost (R : ℝ) : Prop :=
  (∃ x, x ∉ Q.cocycles ∧ Q.soundRatioX x ≤ R) ∨ ∃ z, z ∉ Q.cycles ∧ Q.soundRatioZ z ≤ R

/-- Every row and every column of `H_X` and of `H_Z` has at most `w` nonzero entries (the
low-density parity-check condition). -/
def WeightBounded (w : ℕ) : Prop :=
  (∀ i, weight (Q.HX i) ≤ w) ∧ (∀ j, weight (fun i => Q.HX i j) ≤ w) ∧
    (∀ i, weight (Q.HZ i) ≤ w) ∧ ∀ j, weight (fun i => Q.HZ i j) ≤ w

end CSSCode

variable {r : ℕ}

/-- Computational basis of `r` code blocks: one bit string per block. -/
abbrev JointBasis (Q : Fin r → CSSCode) : Type := (i : Fin r) → Fin (Q i).n → ZMod 2

/-- The phase function of a product of `C^{r-1}Z` gates, the gate `g` acting on qubit `g i` of block
`i` for every `i`: `f(z) = Σ_{g ∈ G} Π_i z_i(g_i)`. -/
def gatePhase {Q : Fin r → CSSCode} (G : Finset ((i : Fin r) → Fin (Q i).n)) (z : JointBasis Q) :
    ZMod 2 :=
  ∑ g ∈ G, ∏ i, z i (g i)

/-- The physical circuit `Π_{g ∈ G} C^{r-1}Z_g`, the diagonal unitary
`|z⟩ ↦ (-1)^{f(z)} |z⟩` on `ℂ^{JointBasis}` (cf. eq. (2.23)). -/
noncomputable def physGate {Q : Fin r → CSSCode} (G : Finset ((i : Fin r) → Fin (Q i).n)) :
    (JointBasis Q → ℂ) →ₗ[ℂ] (JointBasis Q → ℂ) :=
  LinearMap.pi fun z => ((-1 : ℂ) ^ (gatePhase G z).val) • LinearMap.proj z

/-- The coset state `Σ_{y_i ∈ im δ_{i-1}} |x_1 + y_1, …, x_r + y_r⟩` (unnormalized). -/
noncomputable def cosetState {Q : Fin r → CSSCode} (x : JointBasis Q) : JointBasis Q → ℂ :=
  fun z => if ∀ i, z i - x i ∈ (Q i).coboundaries then 1 else 0

/-- The joint code space of the `r` CSS code blocks (the tensor product of their code spaces): the
span of the coset states of cocycles `x_i ∈ ker δ_i`. -/
noncomputable def jointCodeSpace (Q : Fin r → CSSCode) : Submodule ℂ (JointBasis Q → ℂ) :=
  Submodule.span ℂ {ψ | ∃ x : JointBasis Q, (∀ i, x i ∈ (Q i).cocycles) ∧ ψ = cosetState x}

/-- The `r` code blocks **support a nontrivial transversal logical `C^{r-1}Z` gate**: there is a set
`G` of `C^{r-1}Z` gates, each acting on one physical qubit of each block, with every physical qubit
acted on by at most one gate (transversality), whose product preserves the joint code space and
does not act on it as a multiple of the identity (the induced logical operator is nontrivial). -/
def SupportsNontrivialTransversalGate (Q : Fin r → CSSCode) : Prop :=
  ∃ G : Finset ((i : Fin r) → Fin (Q i).n),
    (∀ i, Set.InjOn (fun g => g i) (G : Set ((i : Fin r) → Fin (Q i).n))) ∧
    (∀ ψ ∈ jointCodeSpace Q, physGate G ψ ∈ jointCodeSpace Q) ∧
    ¬ ∃ c : ℂ, ∀ ψ ∈ jointCodeSpace Q, physGate G ψ = c • ψ

/-- Total number of physical qubits of the `r` blocks. -/
def totalQubits (Q : Fin r → CSSCode) : ℕ := ∑ i, (Q i).n

/-- Total number of logical qubits of the `r` blocks. -/
noncomputable def totalLogical (Q : Fin r → CSSCode) : ℕ := ∑ i, (Q i).numLogical

/-- An infinite family of `r`-tuples of **`[[N, Θ(N), Θ(N/(log N)^a)]]` quantum LDPC codes supporting
a nontrivial transversal logical `C^{r-1}Z` gate** (Theorem 1.1, first bullet, with `a = r - 1`):
constants `0 < c`, `0 < C` and a weight bound `w`, and for each `k` blocks `Q_k` with `N_k` total
qubits, `N_k` strictly increasing, every block of at least `c N` qubits, `c N ≤ K ≤ C N` logical
qubits in total, every block of distance between `c N/(log N)^a` and `C N/(log N)^a`, all parity-check
matrices of row and column weight at most `w`, and a nontrivial transversal logical `C^{r-1}Z`. -/
def QLDPCFamilyWithGate (r a : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ w : ℕ, ∃ Q : ℕ → Fin r → CSSCode,
    StrictMono (fun k => totalQubits (Q k)) ∧ ∀ k,
      (∀ i, c * (totalQubits (Q k) : ℝ) ≤ (Q k i).n) ∧
      c * (totalQubits (Q k) : ℝ) ≤ totalLogical (Q k) ∧
      (totalLogical (Q k) : ℝ) ≤ C * totalQubits (Q k) ∧
      (∀ i, (Q k i).DistAtLeast
        (c * totalQubits (Q k) / Real.log (totalQubits (Q k)) ^ a)) ∧
      (∀ i, (Q k i).DistAtMost
        (C * totalQubits (Q k) / Real.log (totalQubits (Q k)) ^ a)) ∧
      (∀ i, (Q k i).WeightBounded w) ∧
      SupportsNontrivialTransversalGate (Q k)

/-- An infinite family of `r`-tuples of **`[[N, Θ(N), Θ(N/(log N)^a)]]` quantum locally testable codes
with soundness `Θ(1/(log N)^a)` supporting a nontrivial transversal logical `C^{r-1}Z` gate**
(Theorem 1.1, second bullet, with `a = 2r - 1`): as `QLDPCFamilyWithGate`, and in addition every block
has soundness between `c/(log N)^a` and `C/(log N)^a`. -/
def QLTCFamilyWithGate (r a : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ w : ℕ, ∃ Q : ℕ → Fin r → CSSCode,
    StrictMono (fun k => totalQubits (Q k)) ∧ ∀ k,
      (∀ i, c * (totalQubits (Q k) : ℝ) ≤ (Q k i).n) ∧
      c * (totalQubits (Q k) : ℝ) ≤ totalLogical (Q k) ∧
      (totalLogical (Q k) : ℝ) ≤ C * totalQubits (Q k) ∧
      (∀ i, (Q k i).DistAtLeast
        (c * totalQubits (Q k) / Real.log (totalQubits (Q k)) ^ a)) ∧
      (∀ i, (Q k i).DistAtMost
        (C * totalQubits (Q k) / Real.log (totalQubits (Q k)) ^ a)) ∧
      (∀ i, (Q k i).SoundAtLeast (c / Real.log (totalQubits (Q k)) ^ a)) ∧
      (∀ i, (Q k i).SoundAtMost (C / Real.log (totalQubits (Q k)) ^ a)) ∧
      (∀ i, (Q k i).WeightBounded w) ∧
      SupportsNontrivialTransversalGate (Q k)

end TransvCZAlmostGood


