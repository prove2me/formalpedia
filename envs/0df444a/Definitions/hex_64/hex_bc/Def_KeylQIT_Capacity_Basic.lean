-- Prove2me | Definitions.hex_64.hex_bc.Def_KeylQIT_Capacity_Basic
-- name    : KeylQIT_Capacity_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:51.017743+00:00
-- url     : https://prove2.me/theorems/64bcbe59-b160-5a8d-b349-cf9e9c96edeb
-- title:
--   Observable algebras, Heisenberg channels, the cb-norm (6.1), Δ (6.2), achievable rates and capacities C(T, S), C(T, 𝔅), C_c, C_q (Definition 6.1.1, (6.4), (6.11)), and C_θ (6.47)
-- statement:
--   Definitions for Chapter 6 (channel capacity) of Keyl, *Fundamentals of Quantum Information Theory*.
--
--   - `ObsAlg ι`: an **observable algebra** on $\mathbb C^\iota$ (Subsection 2.1.1, p. 11): a subspace of $\mathcal B(\mathbb C^\iota)$ containing $\mathbb 1$ and closed under products and adjoints. `quantumAlg d` is $\mathcal M_d=\mathcal B(\mathbb C^d)$; `classicalAlg d` is $\mathcal C_d=\mathcal C(\{1,\dots,d\})$, the diagonal matrices (6.4), p. 79 and p. 88.
--   - `opNorm`: the operator norm $\|A\|=\sup_{\|\psi\|=1}\|A\psi\|$ (p. 12).
--   - `InAmpliation A n X`, `ampliate n T`: $\mathcal A\otimes\mathcal B(\mathbb C^n)$ (operators whose $n\times n$ blocks lie in $\mathcal A$) and $T\otimes\mathrm{Id}_n$ (apply $T$ blockwise).
--   - `cbNorm A T`: $\|T\|_{cb}=\sup_{n\in\mathbb N}\|T\otimes\mathrm{Id}_n\|$ (6.1), p. 78, on $\mathcal A$, in $[0,\infty]$.
--   - `IsChannel A B T`: $T$ maps $\mathcal A$ into $\mathcal B$, is completely positive on $\mathcal A$ and unital (Definition 2.3.1, p. 20, Heisenberg picture).
--   - `piKron`, `algPow A M`, `tensorPow M T`, `algTensor`, `kronMap`: tensor products $A_1\otimes\cdots\otimes A_M$ on $(\mathbb C^\iota)^{\otimes M}$, the tensor power $\mathcal A^{\otimes M}$, the tensor power $T^{\otimes M}$ (with $T^{\otimes M}(A_1\otimes\cdots\otimes A_M)=T(A_1)\otimes\cdots\otimes T(A_M)$), $\mathcal A\otimes\mathcal A'$ and $T_1\otimes T_2$.
--   - `transposition ι`: $\Theta(A)=A^T$ in the canonical basis.
--   - `errorDelta A₁ A₂ T B₁ B₂ S`: $\Delta(T,S)=\inf_{E,D}\|ETD-S\|_{cb}$ over channels $E:\mathcal A_2\to\mathcal B_2$, $D:\mathcal B_1\to\mathcal A_1$ ((6.2), p. 78, with $\mathrm{Id}_{\mathcal B}$ replaced by $S$ as on p. 79).
--   - `IsAchievableRate … c`: Definition 6.1.1, p. 79: for every pair of sequences $M_j,N_j$ with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$, $\lim_j\Delta(T^{\otimes M_j},S^{\otimes N_j})=0$.
--   - `capacity`: $C(T,S)$, the supremum of achievable rates in $[0,\infty]$; `capacityAlg`: $C(T,\mathcal B)=C(T,\mathrm{Id}_{\mathcal B})$; `classicalCapacity`, `quantumCapacity`: $C_c(T)=C(T,\mathcal C_2)$, $C_q(T)=C(T,\mathcal M_2)$ (6.11), p. 80.
--   - `log2E`, `thetaCapacity A₁ T`: $C_\theta(T)=\log_2\|T\Theta\|_{cb}$ (6.47), p. 88, with $\log_2\infty=\infty$.
--
--   **Formalization Note.** A linear map $T:\mathcal A\to\mathcal B$ is represented by a linear map on the ambient matrix algebra; only its values on $\mathcal A$ enter (for $T^{\otimes M}$ on $\mathcal A^{\otimes M}$ by multilinearity). Composition $ETD$ is $E\circ T\circ D$. All capacities and cb-norms take values in $[0,\infty]$. `log2E` clips arguments below $1$ to $0$; it is only applied to cb-norms of unital maps, which are at least $1$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 2.1.1, Definition 2.3.1, Definition 6.1.1 and Equations (6.1), (6.2), (6.4), (6.11), (6.47), pp. 11, 20, 78–80, 88

import Mathlib

open scoped Matrix Kronecker ENNReal NNReal ComplexOrder

/-!
# Channel capacity in the cb-norm (Keyl, Chapter 6, Section 6.1)

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1,
Section 2.1.1 (observable algebras, pp. 11–12), Definition 2.3.1 (channels, p. 20),
Section 6.1 (pp. 78–81) and Subsection 6.3.2 (pp. 88–89).

* The Hilbert space `ℂ^ι` is indexed by a finite type `ι`; `B(ℂ^ι)` is `Matrix ι ι ℂ`
  with the operator norm `‖A‖ = sup_{‖ψ‖=1} ‖Aψ‖` (p. 12).
* An **observable algebra** on `ℂ^ι` (p. 11) is a linear subspace of `B(ℂ^ι)` containing `𝟙`
  and closed under products and adjoints (closed automatically, since `ℂ^ι` is finite
  dimensional): a `StarSubalgebra ℂ (Matrix ι ι ℂ)`. The quantum algebra `M_d = B(ℂ^d)` is `⊤`;
  the classical algebra `C_d = C({1,…,d})` is the algebra of diagonal matrices (p. 88: "elements
  of `C_d` are just diagonal matrices").
* A linear map `T : A → B` between observable algebras `A ⊆ B(ℂ^ι₁)`, `B ⊆ B(ℂ^ι₂)` is
  represented by a linear map `Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ`; only its values on `A`
  enter any definition below (cb-norm, channel property, tensor powers on `A^{⊗M}`), so the
  values off `A` are irrelevant.
* Channels are in the Heisenberg picture: `T : A → B` is a unital completely positive map
  (Definition 2.3.1, p. 20; Section 6.1: `T : A₁ → A₂`, encodings `E : A₂ → 𝔅`, decodings
  `D : 𝔅 → A₁`, `ETD : 𝔅 → 𝔅`, composition `ETD = E ∘ T ∘ D`).
-/

noncomputable section

namespace KeylQIT.Capacity

variable {ι ι₁ ι₂ κ₁ κ₂ : Type*}

/-- The operator norm `‖A‖ = sup_{‖ψ‖ = 1} ‖Aψ‖` of `A ∈ B(ℂ^ι)` (p. 12). -/
def opNorm [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

/-- An **observable algebra** on `ℂ^ι` (Section 2.1.1, p. 11): a subspace of `B(ℂ^ι)`
containing `𝟙`, closed under products and adjoints. -/
abbrev ObsAlg (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  StarSubalgebra ℂ (Matrix ι ι ℂ)

/-- The quantum algebra `M_d = B(ℂ^d)` (Eq. (6.4), p. 79). -/
def quantumAlg (d : ℕ) : ObsAlg (Fin d) := ⊤

/-- The classical algebra `C_d = C({1,…,d})` (Eq. (6.4), p. 79), realized as the diagonal
matrices in `B(ℂ^d)` (p. 88). -/
def classicalAlg (d : ℕ) : ObsAlg (Fin d) :=
  StarAlgebra.adjoin ℂ (Set.range (Matrix.diagonal : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ))

/-- The `(k, l)` block of an operator on `ℂ^ι ⊗ ℂ^n` (system first, ancilla `ℂ^n` second). -/
def blockOf {n : ℕ} (X : Matrix (ι × Fin n) (ι × Fin n) ℂ) (k l : Fin n) : Matrix ι ι ℂ :=
  fun i j => X (i, k) (j, l)

/-- `A ⊗ B(ℂ^n)` inside `B(ℂ^ι ⊗ ℂ^n)`: the operators all of whose `n × n` blocks lie in `A`. -/
def InAmpliation [Fintype ι] [DecidableEq ι] (A : ObsAlg ι) (n : ℕ)
    (X : Matrix (ι × Fin n) (ι × Fin n) ℂ) : Prop :=
  ∀ k l, blockOf X k l ∈ A

/-- The ampliation `T ⊗ Id_n : B(ℂ^ι₁) ⊗ B(ℂ^n) → B(ℂ^ι₂) ⊗ B(ℂ^n)`, applying `T` to every block. -/
def ampliate (n : ℕ) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (X : Matrix (ι₁ × Fin n) (ι₁ × Fin n) ℂ) : Matrix (ι₂ × Fin n) (ι₂ × Fin n) ℂ :=
  fun p q => T (blockOf X p.2 q.2) p.1 q.1

/-- The **cb-norm** `‖T‖_cb = sup_{n ∈ ℕ} ‖T ⊗ Id_n‖` (Eq. (6.1), p. 78) of a linear map
`T : A → B(ℂ^ι₂)` defined on the observable algebra `A`, where `‖T ⊗ Id_n‖` is the
operator-norm-to-operator-norm norm of `T ⊗ Id_n` on `A ⊗ B(ℂ^n)`. Valued in `[0, ∞]`. -/
def cbNorm [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (A : ObsAlg ι₁)
    (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (X : Matrix (ι₁ × Fin n) (ι₁ × Fin n) ℂ) (_ : InAmpliation A n X)
    (_ : opNorm X ≤ 1), ENNReal.ofReal (opNorm (ampliate n T X))

/-- A **channel** `T : A → B` in the Heisenberg picture (Definition 2.3.1, p. 20, and the
convention following it): `T` maps `A` into `B`, is completely positive on `A`
(`T ⊗ Id_n` is positive on `A ⊗ B(ℂ^n)` for all `n ∈ ℕ`) and unital (`T(𝟙) = 𝟙`). -/
def IsChannel [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : ObsAlg ι₁) (B : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : Prop :=
  (∀ X ∈ A, T X ∈ B) ∧
  (∀ (n : ℕ) (X : Matrix (ι₁ × Fin n) (ι₁ × Fin n) ℂ), InAmpliation A n X →
    X.PosSemidef → (ampliate n T X).PosSemidef) ∧
  T 1 = 1

/-- The tensor product `⊗_k Y_k` of `M` operators on `ℂ^ι`, an operator on
`(ℂ^ι)^{⊗M} = ℂ^{Fin M → ι}`. -/
def piKron {M : ℕ} (Y : Fin M → Matrix ι ι ℂ) : Matrix (Fin M → ι) (Fin M → ι) ℂ :=
  fun i j => ∏ k, Y k (i k) (j k)

/-- The tensor power `A^{⊗M} ⊆ B((ℂ^ι)^{⊗M})` of an observable algebra: the observable
algebra generated by the products `A₁ ⊗ ⋯ ⊗ A_M`, `A_k ∈ A` (for `M = 0` it is `ℂ𝟙`). -/
def algPow [Fintype ι] [DecidableEq ι] (A : ObsAlg ι) (M : ℕ) : ObsAlg (Fin M → ι) :=
  StarAlgebra.adjoin ℂ {X | ∃ Y : Fin M → Matrix ι ι ℂ, (∀ k, Y k ∈ A) ∧ X = piKron Y}

/-- The tensor product `A ⊗ A'` of observable algebras inside `B(ℂ^ι ⊗ ℂ^κ)`. -/
def algTensor [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    (A : ObsAlg ι₁) (A' : ObsAlg κ₁) : ObsAlg (ι₁ × κ₁) :=
  StarAlgebra.adjoin ℂ {X | ∃ a ∈ A, ∃ b ∈ A', X = a ⊗ₖ b}

/-- The tensor power `T^{⊗M}`, the linear map with `T^{⊗M}(A₁ ⊗ ⋯ ⊗ A_M) = T(A₁) ⊗ ⋯ ⊗ T(A_M)`,
written through matrix units: `T^{⊗M}(X) = ∑_{a,b} X_{ab} ⊗_k T(|a_k⟩⟨b_k|)`. -/
def tensorPow [Fintype ι₁] [DecidableEq ι₁] (M : ℕ) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) :
    Matrix (Fin M → ι₁) (Fin M → ι₁) ℂ →ₗ[ℂ] Matrix (Fin M → ι₂) (Fin M → ι₂) ℂ where
  toFun X := ∑ a : Fin M → ι₁, ∑ b : Fin M → ι₁,
    X a b • piKron (fun k => T (Matrix.single (a k) (b k) 1))
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The tensor product `T₁ ⊗ T₂` of two linear maps, with
`(T₁ ⊗ T₂)(a ⊗ b) = T₁(a) ⊗ T₂(b)`, written through matrix units. -/
def kronMap [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    (T₁ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) (T₂ : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) :
    Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ →ₗ[ℂ] Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ where
  toFun X := ∑ p : ι₁ × κ₁, ∑ q : ι₁ × κ₁,
    X p q • (T₁ (Matrix.single p.1 q.1 1) ⊗ₖ T₂ (Matrix.single p.2 q.2 1))
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The transposition `Θ(A) = Aᵀ` on `B(ℂ^ι)` in the canonical basis of `ℂ^ι` (pp. 78, 88). -/
def transposition (ι : Type*) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (Matrix.transposeLinearEquiv ι ι ℂ ℂ).toLinearMap

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The error quantity `Δ(T, S) = inf_{E,D} ‖E T D − S‖_cb` (Eq. (6.2), p. 78, with the ideal
channel replaced by a channel `S : B₁ → B₂`, p. 79), for `T : A₁ → A₂`; the infimum runs over all
channels `E : A₂ → B₂` (encodings) and `D : B₁ → A₁` (decodings). -/
def errorDelta (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (B₁ : ObsAlg κ₁) (B₂ : ObsAlg κ₂) (S : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) : ℝ≥0∞ :=
  ⨅ (E : Matrix ι₂ ι₂ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) (D : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ)
    (_ : IsChannel A₂ B₂ E) (_ : IsChannel B₁ A₁ D), cbNorm B₁ (E ∘ₗ T ∘ₗ D - S)

/-- **Achievable rate** (Definition 6.1.1, p. 79, generalized to a target channel `S`, p. 79):
`c ≥ 0` is achievable for `T` with respect to `S` if for any pair of sequences `M_j, N_j` with
`M_j → ∞` and `limsup_j N_j / M_j < c` we have `lim_j Δ(T^{⊗M_j}, S^{⊗N_j}) = 0`.
The ratio is computed in `[0, ∞]` (so the `limsup` always exists). -/
def IsAchievableRate (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (B₁ : ObsAlg κ₁) (B₂ : ObsAlg κ₂) (S : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) (c : ℝ≥0) :
    Prop :=
  ∀ M N : ℕ → ℕ, Filter.Tendsto M Filter.atTop Filter.atTop →
    Filter.limsup (fun j => (N j : ℝ≥0∞) / (M j : ℝ≥0∞)) Filter.atTop < (c : ℝ≥0∞) →
    Filter.Tendsto
      (fun j => errorDelta (algPow A₁ (M j)) (algPow A₂ (M j)) (tensorPow (M j) T)
        (algPow B₁ (N j)) (algPow B₂ (N j)) (tensorPow (N j) S))
      Filter.atTop (nhds 0)

/-- The generalized **capacity** `C(T, S)` (p. 79): the supremum of all achievable rates of `T`
with respect to `S`, in `[0, ∞]` (`C(T, S) = ∞` when every `c > 0` is achievable). -/
def capacity (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (B₁ : ObsAlg κ₁) (B₂ : ObsAlg κ₂) (S : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ) : ℝ≥0∞ :=
  ⨆ (c : ℝ≥0) (_ : IsAchievableRate A₁ A₂ T B₁ B₂ S c), (c : ℝ≥0∞)

/-- The **capacity** `C(T, 𝔅)` of `T : A₁ → A₂` with respect to the observable algebra `𝔅`
(Definition 6.1.1, p. 79): the generalized capacity with the ideal channel `Id_𝔅`. -/
def capacityAlg (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (B : ObsAlg κ₁) : ℝ≥0∞ :=
  capacity A₁ A₂ T B B LinearMap.id

/-- The **classical capacity** `C_c(T) = C(T, C₂)` (Eq. (6.11), p. 80). -/
def classicalCapacity (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂)
    (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : ℝ≥0∞ :=
  capacityAlg A₁ A₂ T (classicalAlg 2)

/-- The **quantum capacity** `C_q(T) = C(T, M₂)` (Eq. (6.11), p. 80). -/
def quantumCapacity (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂)
    (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : ℝ≥0∞ :=
  capacityAlg A₁ A₂ T (quantumAlg 2)

/-- `log₂` on `[0, ∞]`, with `log₂ ∞ = ∞` and values clipped at `0` (only arguments `≥ 1` are
used: the cb-norm of a unital map is at least `‖T(𝟙)‖ = 1`). -/
def log2E (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Real.logb 2 x.toReal)

/-- `C_θ(T) = log₂ ‖TΘ‖_cb` (Eq. (6.47), p. 88) for a channel `T : A₁ → A₂` whose output
algebra `A₁ ⊆ B(ℂ^ι₁)` is mapped into itself by the transposition `Θ` of `B(ℂ^ι₁)` (e.g.
`A₁ = B(ℂ^ι₁)` or a classical algebra, on which `Θ` is the identity, p. 89); the cb-norm of
`TΘ` is taken on `A₁`. -/
def thetaCapacity (A₁ : ObsAlg ι₁) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) : ℝ≥0∞ :=
  log2E (cbNorm A₁ (T ∘ₗ transposition ι₁))

end KeylQIT.Capacity


