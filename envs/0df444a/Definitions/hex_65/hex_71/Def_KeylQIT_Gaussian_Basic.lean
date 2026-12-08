-- Prove2me | Definitions.hex_65.hex_71.Def_KeylQIT_Gaussian_Basic
-- name    : KeylQIT_Gaussian_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:43.635349+00:00
-- url     : https://prove2.me/theorems/657170ca-9af8-5f0d-a876-ab50a7d59286
-- title:
--   Section 3.3: $L^2(\mathbb R^d)$, Weyl operators, Gaussian states (3.63), covariance matrices (3.62), separability (footnote 5) and the partial transpose $A^T=CA^*C$
-- statement:
--   The objects of Section 3.3 (Keyl, pp. 38–41), for a system whose canonical degrees of freedom (modes) form a finite type $\iota$.
--
--   * **Hilbert space** $L^2(\mathbb R^\iota)$ (the Schrödinger representation, p. 38). Phase space $V=\mathbb R^{\iota\times\{0,1\}}$, with $(j,0)$ the position coordinate $Q_j=R_{2j-1}$ and $(j,1)$ the momentum coordinate $P_j=R_{2j}$ of mode $j$.
--   * **Symplectic matrix** $\sigma=\mathrm{diag}(J,\dots,J)$, $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ (3.58).
--   * **Weyl operators** $W(x)=\exp(i\,x\cdot\sigma\cdot R)$ (3.59): for $x=(a_j,b_j)_j$, $x\cdot\sigma\cdot R=\sum_j(a_jP_j-b_jQ_j)$ and $(W(x)g)(s)=\exp\!\big(-i\sum_j(b_js_j+a_jb_j/2)\big)\,g(s+a)$; they satisfy the Weyl relations (3.60). Only the matrix elements $\langle f,W(x)g\rangle=\int\overline{f(s)}\,(W(x)g)(s)\,ds$ are used.
--   * **Density operator**: a positive bounded operator $\rho$ with $\sum_k\langle b_k,\rho b_k\rangle=1$ in every orthonormal basis $(b_k)$ (positive, trace class, trace one).
--   * **Gaussian state** with mean $m$ and correlation matrix $\alpha$ (3.63): a density operator $\rho$ on $L^2(\mathbb R^\iota)$, $\alpha$ real symmetric, with $\mathrm{tr}(W(x)\rho)=\sum_k\langle b_k,W(x)\rho\,b_k\rangle=\exp(i\,m\cdot x-\tfrac14x\cdot\alpha\cdot x)$ for all $x\in V$ (in every orthonormal basis).
--   * **Covariance matrix** (3.62): $\alpha$ real symmetric with $\alpha+i\sigma\ge0$.
--   * For a bipartite system with Alice's modes $\iota_A$ and Bob's modes $\iota_B$ the modes are $\iota_A\sqcup\iota_B$, $L^2(\mathbb R^{\iota_A\sqcup\iota_B})=L^2(\mathbb R^{\iota_A})\otimes L^2(\mathbb R^{\iota_B})$ and $V=V_A\oplus V_B$; $M_A\oplus M_B$ is the block diagonal matrix and $\tilde\sigma=(-\sigma_A)\oplus\sigma_B$ (3.69).
--   * **Partial transpose** on Alice's factor (p. 40): with $C$ the complex conjugation of wave functions in position representation and $A^T=CA^*C$, $\tau=\rho^{T_A}$ is the bounded operator with $\langle f_A\otimes f_B,\tau(g_A\otimes g_B)\rangle=\langle Cg_A\otimes f_B,\rho(Cf_A\otimes g_B)\rangle$ for all $f_A,g_A,f_B,g_B$. **ppt**: such a $\tau$ exists and is positive.
--   * **Separable** (Definition 2.2.5 and footnote 5, p. 39): $\rho$ lies in the trace-norm closure of the convex hull of product states; expressed through the matrix $\big(\langle e_p,\rho e_q\rangle\big)_{p,q}$ in a product orthonormal basis $e_{(i,j)}=b^A_i\otimes b^B_j$ (any such basis) and the published `Dependency50.P33.IsSeparable`.
--
--   **Formalization Note.** Product vectors are handled through the predicate "$F(s)=f(s_A)g(s_B)$ almost everywhere" rather than a constructed tensor product; such an $F\in L^2$ exists for all $f,g\in L^2$, so the universally quantified definitions are not vacuous. The integral defining $\langle f,W(x)g\rangle$ is absolutely convergent for $f,g\in L^2$, and the trace sums converge absolutely in every basis for trace class $\rho$, so no default value of an integral or series enters.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Eqs. (3.57)–(3.63), pp. 38–39; Section 3.3.3 and footnote 5, p. 39; p. 40

import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33

noncomputable section

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder

namespace KeylQIT.Gaussian

/-!
# Phase space, Weyl operators, Gaussian states, separability and ppt in infinite dimensions

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Section 3.3,
pp. 38–41 (PDF 39–42): Eqs. (3.57)–(3.63), Section 3.3.3, footnote 5 (p. 39) and the
partial transpose of p. 40.

A system with finitely many canonical degrees of freedom (modes) `ι` lives on the Schrödinger
representation space `L²(ℝ^ι)`. Phase space `V = ℝ^{2|ι|}` is indexed by `ι × Fin 2`, with
`(j, 0)` the position coordinate `Q_j = R_{2j-1}` and `(j, 1)` the momentum coordinate
`P_j = R_{2j}` of mode `j`. A bipartite system with Alice's modes `ιA` and Bob's modes `ιB` has
modes `ιA ⊕ ιB`, Hilbert space `L²(ℝ^{ιA ⊕ ιB}) = L²(ℝ^{ιA}) ⊗ L²(ℝ^{ιB})` and phase space
`V = V_A ⊕ V_B`.
-/

/-- The Schrödinger representation space `L²(ℝ^ι)` of a system with canonical degrees of
freedom `ι` (p. 38: "`H = L²(ℝ^d)`"). -/
abbrev L2 (ι : Type) [Fintype ι] : Type := Lp ℂ 2 (volume : Measure (ι → ℝ))

/-- The `2 × 2` block `J = [[0, 1], [-1, 0]]` of Eq. (3.58). -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The symplectic matrix `σ = diag(J, …, J)` of Eq. (3.58) on the phase space `ℝ^{ι × Fin 2}`
(index `(j, 0)` is `Q_j`, `(j, 1)` is `P_j`). -/
def sympl (ι : Type) [DecidableEq ι] : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  fun x y => if x.1 = y.1 then J x.2 y.2 else 0

/-- A real matrix viewed as a complex matrix. -/
def complexify {n : Type} (M : Matrix n n ℝ) : Matrix n n ℂ := M.map (fun r => (r : ℂ))

/-- Matrix element `⟪f, W(x) g⟫` of the Weyl operator `W(x) = exp(i x·σ·R)` (Eq. (3.59)) in the
Schrödinger representation. With `x = (a_j, b_j)_j` (`a_j = x (j,0)`, `b_j = x (j,1)`) one has
`x·σ·R = Σ_j (a_j P_j − b_j Q_j)`, and for `Q_j` multiplication by `s_j`, `P_j = −i ∂/∂s_j`,
`(W(x) g)(s) = exp(−i Σ_j (b_j s_j + a_j b_j / 2)) · g(s + a)`. These operators satisfy the Weyl
relations (3.60). The integral is absolutely convergent for `f, g ∈ L²`. -/
def weylInner {ι : Type} [Fintype ι] (x : ι × Fin 2 → ℝ) (f g : L2 ι) : ℂ :=
  ∫ s : ι → ℝ, conj (f s) *
    (cexp (-(I * (((∑ j, (x (j, 1) * s j + x (j, 0) * x (j, 1) / 2)) : ℝ) : ℂ))) *
      g (s + fun j => x (j, 0)))

/-- A density operator (state) `ρ ∈ S(H)` on a Hilbert space `H`: a positive bounded operator
with `tr ρ = Σ_k ⟪b_k, ρ b_k⟫ = 1` in every orthonormal basis `b` (equivalently: positive, trace
class, trace one). -/
def IsDensityOperator {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : H →L[ℂ] H) : Prop :=
  ρ.IsPositive ∧ ∀ (κ : Type) (b : HilbertBasis κ ℂ H), HasSum (fun k => ⟪b k, ρ (b k)⟫_ℂ) 1

/-- **Gaussian state** with mean `m` and correlation (covariance) matrix `α`, Eq. (3.63), p. 39:
`ρ` is a density operator on `L²(ℝ^ι)`, `α` is real symmetric, and the quantum characteristic
function is `tr(W(x)ρ) = exp(i m·x − ¼ x·α·x)` for every phase space point `x`. The trace
`tr(W(x)ρ) = Σ_k ⟪b_k, W(x) ρ b_k⟫` is required to converge to this value in every orthonormal
basis `b` of `L²(ℝ^ι)` (it does for every trace class `ρ`). -/
def IsGaussianState {ι : Type} [Fintype ι] (ρ : L2 ι →L[ℂ] L2 ι) (m : ι × Fin 2 → ℝ)
    (α : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) : Prop :=
  IsDensityOperator ρ ∧ α.IsSymm ∧
    ∀ (x : ι × Fin 2 → ℝ) (κ : Type) (b : HilbertBasis κ ℂ (L2 ι)),
      HasSum (fun k => weylInner x (b k) (ρ (b k)))
        (cexp (I * ((m ⬝ᵥ x : ℝ) : ℂ) - ((x ⬝ᵥ (α *ᵥ x) : ℝ) : ℂ) / 4))

/-- **Covariance matrix** (Eqs. (3.61)–(3.62), p. 39): a real symmetric matrix `α` on the phase
space of the modes `ι` with `α + iσ ≥ 0` (positive semidefinite as a complex matrix). These are
the covariance matrices `α_A`, `α_B` of Theorem 3.3.1. -/
def IsCovarianceMatrix {ι : Type} [DecidableEq ι] (α : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) :
    Prop :=
  α.IsSymm ∧ (complexify α + I • complexify (sympl ι)).PosSemidef

/-- The block diagonal matrix `M_A ⊕ M_B = [[M_A, 0], [0, M_B]]` on `V = V_A ⊕ V_B`, with
respect to the phase space index `(ιA ⊕ ιB) × Fin 2` of the bipartite system. -/
def blockDiag {ιA ιB R : Type} [Zero R] (MA : Matrix (ιA × Fin 2) (ιA × Fin 2) R)
    (MB : Matrix (ιB × Fin 2) (ιB × Fin 2) R) :
    Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) R :=
  fun x y =>
    match x.1, y.1 with
    | Sum.inl i, Sum.inl j => MA (i, x.2) (j, y.2)
    | Sum.inr i, Sum.inr j => MB (i, x.2) (j, y.2)
    | _, _ => 0

/-- `σ̃ = (−σ_A) ⊕ σ_B`, Eq. (3.69), p. 41. -/
def sigmaTilde (ιA ιB : Type) [DecidableEq ιA] [DecidableEq ιB] :
    Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ :=
  blockDiag (-sympl ιA) (sympl ιB)

/-- `F = f ⊗ g` in `L²(ℝ^{ιA ⊕ ιB}) = L²(ℝ^{ιA}) ⊗ L²(ℝ^{ιB})`: `F(s) = f(s_A) g(s_B)` almost
everywhere. (Every pair `f, g` has such an `F`.) -/
def IsTensorVector {ιA ιB : Type} [Fintype ιA] [Fintype ιB] (F : L2 (ιA ⊕ ιB)) (f : L2 ιA)
    (g : L2 ιB) : Prop :=
  ∀ᵐ s ∂(volume : Measure (ιA ⊕ ιB → ℝ)),
    F s = f (fun i => s (Sum.inl i)) * g (fun j => s (Sum.inr j))

/-- `F = (C f) ⊗ g`, with `C` complex conjugation of the wave function in position
representation (p. 40): `F(s) = conj(f(s_A)) g(s_B)` almost everywhere. -/
def IsConjTensorVector {ιA ιB : Type} [Fintype ιA] [Fintype ιB] (F : L2 (ιA ⊕ ιB))
    (f : L2 ιA) (g : L2 ιB) : Prop :=
  ∀ᵐ s ∂(volume : Measure (ιA ⊕ ιB → ℝ)),
    F s = conj (f (fun i => s (Sum.inl i))) * g (fun j => s (Sum.inr j))

/-- `τ` is the **partial transpose** `ρ^{T_A}` of `ρ` on Alice's factor (p. 40): the transpose
`A^T = C A* C`, `C` the complex conjugation in position representation, applied to Alice's
tensor factor. On product vectors,
`⟪f_A ⊗ f_B, τ (g_A ⊗ g_B)⟫ = ⟪C g_A ⊗ f_B, ρ (C f_A ⊗ g_B)⟫`, which for `ρ = ρ_A ⊗ ρ_B` is
`⟪f_A, ρ_A^T g_A⟫ ⟪f_B, ρ_B g_B⟫`. Product vectors span a dense subspace, so a bounded `τ` is
determined by these matrix elements. -/
def IsPartialTranspose {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    (ρ τ : L2 (ιA ⊕ ιB) →L[ℂ] L2 (ιA ⊕ ιB)) : Prop :=
  ∀ (fA gA : L2 ιA) (fB gB : L2 ιB) (F G F' G' : L2 (ιA ⊕ ιB)),
    IsTensorVector F fA fB → IsTensorVector G gA gB →
      IsConjTensorVector F' gA fB → IsConjTensorVector G' fA gB →
        ⟪F, τ G⟫_ℂ = ⟪F', ρ G'⟫_ℂ

/-- **ppt** (p. 40 and Definition 2.4.4): the partial transpose of `ρ` is a positive operator. -/
def IsPPT {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    (ρ : L2 (ιA ⊕ ιB) →L[ℂ] L2 (ιA ⊕ ιB)) : Prop :=
  ∃ τ : L2 (ιA ⊕ ιB) →L[ℂ] L2 (ιA ⊕ ιB), IsPartialTranspose ρ τ ∧ τ.IsPositive

/-- Matrix of `ρ` in the orthonormal family `E`: `(p, q) ↦ ⟪E p, ρ (E q)⟫`. -/
def coeffMatrix {ιA ιB IA IB : Type} [Fintype ιA] [Fintype ιB]
    (E : IA × IB → L2 (ιA ⊕ ιB)) (ρ : L2 (ιA ⊕ ιB) →L[ℂ] L2 (ιA ⊕ ιB)) :
    Matrix (IA × IB) (IA × IB) ℂ :=
  fun p q => ⟪E p, ρ (E q)⟫_ℂ

/-- **Separable** state on `L²(ℝ^{ιA}) ⊗ L²(ℝ^{ιB})` (Definition 2.2.5 extended to infinite
dimensions as in footnote 5, p. 39): `ρ` lies in the trace-norm closure of the convex hull of
product states. Expressed in the product orthonormal basis `E (i, j) = b_A i ⊗ b_B j` built from
any orthonormal bases `b_A`, `b_B` of the two factors, this is the published
`QAlgorithms.Papers.Independent.Dependency50.P33.IsSeparable` of the coefficient matrix (the
unitary `L² → ℓ²(I_A × I_B)` maps product states to product states and preserves the trace
norm, so the choice of bases does not matter). -/
def IsSeparable {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    (ρ : L2 (ιA ⊕ ιB) →L[ℂ] L2 (ιA ⊕ ιB)) : Prop :=
  ∀ (IA IB : Type) (bA : HilbertBasis IA ℂ (L2 ιA)) (bB : HilbertBasis IB ℂ (L2 ιB))
    (E : IA × IB → L2 (ιA ⊕ ιB)),
    (∀ p : IA × IB, IsTensorVector (E p) (bA p.1) (bB p.2)) →
      QAlgorithms.Papers.Independent.Dependency50.P33.IsSeparable (coeffMatrix E ρ)

end KeylQIT.Gaussian


