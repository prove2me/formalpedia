-- Prove2me | Definitions.hex_b8.hex_ee.Def_CVShadowTomo_PhaseSpace
-- name    : CVShadowTomo_PhaseSpace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:37:55.077057+00:00
-- url     : https://prove2.me/theorems/b8eee65b-da2e-5b39-a381-823103a95d34
-- title:
--   CV systems in the Fock basis: $\mathcal D(x)$, $\chi_Z$, Weyl inversion, $U_S\cdot U_S^\dagger$, $\mathcal G_{X,Y}$, moments, weighted norms, reduced states, $\tau_\nu$, $\mathcal N_\lambda$
-- statement:
--   An $m$-mode system has the Hilbert space $\mathcal H_m=L^2(\mathbb R^m)\cong\ell^2(\mathbb N^m)$ with Fock basis $|\mathbf n\rangle$; operators are given by their Fock matrix elements $\langle\mathbf n|X|\mathbf n'\rangle$, and trace class, the trace norm $\|\cdot\|_1\in[0,\infty]$ and states are the published ones. Modes form a finite type ($\{1,\dots,m\}$, or the modes of a region $A$).
--
--   - **Phase space** $\mathbb R^{2m}$ in block ordering $R=(X_1,\dots,X_m,P_1,\dots,P_m)$; $x^{(j)}=(x_j,x_{j+m})$; $\Omega=\begin{pmatrix}0&\mathbb 1\\-\mathbb 1&0\end{pmatrix}$ (15); $\|x\|^2=\sum_kx_k^2$; $S$ is **symplectic** if $S\Omega S^\intercal=\Omega$.
--   - **Displacement** $\mathcal D(x)=e^{-ix^\intercal\Omega R}=\exp\sum_j(\alpha_j(x)a_j^\dagger-\alpha_j(x)^*a_j)$ with $\alpha_j(x)=(x_j+ix_{j+m})/\sqrt2$ (20)-(22), as the tensor product of the single-mode Fock matrices of $e^{za^\dagger-\bar za}$.
--   - **Products and trace** of coefficient arrays: $\langle\mathbf n|XY|\mathbf n'\rangle=\sum_{\mathbf k}\langle\mathbf n|X|\mathbf k\rangle\langle\mathbf k|Y|\mathbf n'\rangle$, $\operatorname{Tr}X=\sum_{\mathbf n}\langle\mathbf n|X|\mathbf n\rangle$; $|\mathbf n_1\rangle\langle\mathbf n_2|$.
--   - **Characteristic function** $\chi_Z(x)=\operatorname{Tr}[Z\mathcal D(x)]$ (28) and the **Weyl inversion** (29): the operator with characteristic function $\chi$ has $\langle\mathbf n|Z|\mathbf n'\rangle=\int\frac{d^{2m}x}{(2\pi)^m}\chi(x)\langle\mathbf n|\mathcal D(-x)|\mathbf n'\rangle$.
--   - **Symplectic conjugation** $U_SZU_S^\dagger$: the operator with characteristic function $x\mapsto\chi_Z(S^{-1}x)$ (by (35)). **Gaussian channel** $\mathcal G_{X,Y}$: $\chi_{\mathcal G_{X,Y}(Z)}(u)=\chi_Z(\Omega^\intercal X^\intercal\Omega u)e^{-\frac14u^\intercal\Omega^\intercal Y\Omega u}$ (46).
--   - **Coherent states** $|y\rangle=\mathcal D(y)|0\rangle$, $\langle\mathbf n|y\rangle=\prod_je^{-|\alpha_j(y)|^2/2}\alpha_j(y)^{n_j}/\sqrt{n_j!}$ (27); $\langle v|Z|v\rangle$.
--   - **Moments**: $H=I+N$ is diagonal, $H^s|\mathbf n\rangle=(1+|\mathbf n|)^s|\mathbf n\rangle$, $|\mathbf n|=\sum_jn_j$; the expected value (12) $\operatorname{Tr}[XH^s]=\sum_{\mathbf n}(1+|\mathbf n|)^s\langle\mathbf n|X|\mathbf n\rangle\in[0,+\infty]$. **Weighted trace norm** $\|X\|_1^{(\alpha)}=\|H^{\alpha/2}XH^{\alpha/2}\|_1$ (p. 11); **Hilbert–Schmidt norm** $\|X\|_2\in[0,\infty]$; Hermitian operators; **contractions** $\|X\|_\infty\le1$ (every finite matrix element $|\langle v|X|w\rangle|\le\|v\|\|w\|$).
--   - **Regions**: for $A\subseteq\{1,\dots,m\}$, the reduced state $\rho_A=\operatorname{Tr}_{A^c}\rho$, the embedding $u_A\mapsto(u_A,0)$ of $\mathbb R^{2|A|}$ into $\mathbb R^{2m}$ and the restriction $x\mapsto x_A$.
--   - **Schwartz operators** $\mathfrak S(\mathcal H)$: trace-class operators whose characteristic function is a Schwartz function; $\mathfrak S(\mathcal H)_0$: those with compactly supported characteristic function (p. 8).
--   - **Thermal state** $\tau_\nu^{\otimes m}$ with $\tau_\nu=\frac1{\nu+1}\sum_n(\frac\nu{\nu+1})^n|n\rangle\langle n|$ (42); **white-noise channel** $\mathcal N_\lambda(Z)=\int\frac{d^{2m}x}{(2\pi\lambda)^m}e^{-\|x\|^2/(2\lambda)}\mathcal D(x)Z\mathcal D(-x)$ (39), entrywise.
--
--   **Formalization Note** Operators are Fock-basis coefficient arrays, not bounded operators; products and traces are the (absolutely convergent, for bounded and trace-class factors) series of coefficients. Operators that the paper defines by a characteristic function are obtained from the paper's own inversion formula (29); for trace-class $Z$ the inversion of $\chi_Z$ returns $Z$. The phase of the symplectic unitary $U_S$ is never needed: only $U_S(\cdot)U_S^\dagger$ appears.
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Section III, pp. 5-8, Eqs. (12)-(48); p. 11

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_27.hex_8c.Def_QAlgorithms_Papers_Independent_Dependency50_P39

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

/-!
# Continuous-variable systems in the Fock basis: phase space, displacements, characteristic
# functions, Gaussian channels, moments and weighted trace norms

Becker, Datta, Lami, Rouzé, *Classical shadow tomography for continuous variables quantum
systems*, arXiv:2211.07578v2, Section III (pp. 5-8), Eqs. (12)-(48), and p. 11 (weighted norm).

The modes of a system are a finite type `ι` (`Fin m` for the `m`-mode system `ℋ_m`, the subtype
`↥A` for a region `A`). `ℋ = L²(ℝ^ι) ≅ ℓ²(ℕ^ι)` through the Fock basis `|n⟩`, `n : ι → ℕ`; an
operator is its (possibly infinite) coefficient array `X n n' = ⟨n|X|n'⟩` (`Op ι`). Trace class,
the trace norm `‖·‖₁` (`traceSize`, valued in `[0, ∞]`, `= ∞` off the trace class) and states
(positive trace-class arrays of trace one) are the published ones of
`QAlgorithms.Papers.Independent.Dependency50.P33`.

Phase space `ℝ^{2m}` uses the paper's BLOCK ordering `R = (X_1,…,X_m,P_1,…,P_m)`: a point is
`x : ι ⊕ ι → ℝ`, `x (inl j) = x_j` (position) and `x (inr j) = x_{j+m}` (momentum), so that
`x^{(j)} = (x (inl j), x (inr j))` is the mode-`j` sub-vector. `Ω = [[0, 1], [−1, 0]]` (15).
The displacement operator is `D(x) = e^{−i x^⊺ΩR} = exp Σ_j (α_j a_j^† − α_j^* a_j)` (20), (22)
with `α_j(x) = (x_j + i x_{j+m})/√2` (21); its Fock coefficients are the tensor product of the
published single-mode `displacementMatrix z = ⟨m|exp(z a^† − z̄ a)|n⟩`.
-/

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass traceSize)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)

/-- Phase-space coordinates of the modes `ι`, block ordering: `inl j` is `X_j`, `inr j` is `P_j`. -/
abbrev PIdx (ι : Type) := ι ⊕ ι

/-- Phase space `ℝ^{2m}` of the modes `ι` (block ordering). -/
abbrev Phase (ι : Type) := PIdx ι → ℝ

/-- Fock labels (occupation numbers) `n ∈ ℕ^ι`. -/
abbrev Occ (ι : Type) := ι → ℕ

/-- Operators on `ℋ = ℓ²(ℕ^ι)`, as Fock-basis coefficient arrays `⟨n|X|n'⟩`. -/
abbrev Op (ι : Type) := Matrix (Occ ι) (Occ ι) ℂ

/-- Real `2m × 2m` matrices acting on phase space. -/
abbrev PMat (ι : Type) := Matrix (PIdx ι) (PIdx ι) ℝ

/-- Measurable structure on real phase-space matrices (the product Borel structure on the
entries), used for probability measures `μ` on the symplectic group. -/
instance instMeasurableSpacePMat (ι : Type) : MeasurableSpace (PMat ι) := MeasurableSpace.pi

/-- The symplectic form `Ω = [[0, 𝟙], [−𝟙, 0]]` (15), block ordering. -/
def omega (ι : Type) [DecidableEq ι] : PMat ι := Matrix.fromBlocks 0 1 (-1) 0

/-- `S` is symplectic: `S Ω S^⊺ = Ω` (p. 7). `Sp(2m)` is the set of these matrices. -/
def IsSymplectic {ι : Type} [Fintype ι] [DecidableEq ι] (S : PMat ι) : Prop :=
  S * omega ι * S.transpose = omega ι

/-- Squared Euclidean norm `‖x‖² = Σ_k x_k²` on phase space (p. 6, after (23)). -/
def sqNorm {ι : Type} [Fintype ι] (x : Phase ι) : ℝ := ∑ k, x k ^ 2

/-- The bilinear form `x^⊺ Ω y`. -/
def symp {ι : Type} [Fintype ι] [DecidableEq ι] (x y : Phase ι) : ℝ :=
  x ⬝ᵥ (omega ι *ᵥ y)

/-- `α_j(x) = (x_j + i x_{j+m})/√2` (21). -/
def alphaC {ι : Type} (x : Phase ι) (j : ι) : ℂ :=
  ((x (Sum.inl j) : ℂ) + Complex.I * (x (Sum.inr j) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The displacement operator `D(x) = e^{−i x^⊺ΩR}` (20) in the Fock basis:
`⟨n|D(x)|n'⟩ = Π_j ⟨n_j| exp(α_j a_j^† − α_j^* a_j) |n'_j⟩` by (22). -/
def disp {ι : Type} [Fintype ι] (x : Phase ι) : Op ι :=
  fun n n' => ∏ j, displacementMatrix (alphaC x j) (n j) (n' j)

/-- Product of two operators given by Fock coefficient arrays:
`⟨n|XY|n'⟩ = Σ_k ⟨n|X|k⟩⟨k|Y|n'⟩` (absolutely convergent whenever `X`, `Y` are bounded). -/
def opMul {ι : Type} (X Y : Op ι) : Op ι := fun n n' => ∑' k, X n k * Y k n'

/-- Trace in the Fock basis, `Tr X = Σ_n ⟨n|X|n⟩` (used on trace-class operators). -/
def opTrace {ι : Type} (X : Op ι) : ℂ := ∑' n, X n n

/-- The rank-one operator `|n₁⟩⟨n₂|`. -/
def dyad {ι : Type} [Fintype ι] (n₁ n₂ : Occ ι) : Op ι :=
  fun n n' => if n = n₁ ∧ n' = n₂ then 1 else 0

/-- Characteristic function `χ_Z(x) = Tr[Z D(x)]` (28). -/
def charFn {ι : Type} [Fintype ι] (Z : Op ι) (x : Phase ι) : ℂ := opTrace (opMul Z (disp x))

/-- The operator with characteristic function `χ`, through the Weyl inversion formula (29):
`⟨n|Z|n'⟩ = ∫ d^{2m}x/(2π)^m χ(x) ⟨n|D(−x)|n'⟩`. For every trace-class `Z`,
`ofChar (charFn Z) = Z`; this is how the paper defines operators by their characteristic
functions (the Gaussian channels (46), `U_S Z U_S^†` through (35), `Z̃_{n₁n₂}` (74)). -/
def ofChar {ι : Type} [Fintype ι] (χ : Phase ι → ℂ) : Op ι :=
  fun n n' => (((2 * Real.pi) ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ x, χ x * disp (-x) n n'

/-- Conjugation by the symplectic unitary: `U_S Z U_S^†`, the operator with characteristic
function `x ↦ χ_Z(S^{−1}x)`, since `U_S^† D(x) U_S = D(S^{−1}x)` by (35). Only this conjugation
enters the paper's statements, so no phase (metaplectic sign) of `U_S` is needed. -/
def sympConj {ι : Type} [Fintype ι] [DecidableEq ι] (S : PMat ι) (Z : Op ι) : Op ι :=
  ofChar (fun x => charFn Z (S⁻¹ *ᵥ x))

/-- The Gaussian channel `𝒢_{X,Y}` of (46): `χ_{𝒢_{X,Y}(Z)}(u) = χ_Z(Ω^⊺X^⊺Ωu) e^{−¼u^⊺Ω^⊺YΩu}`. -/
def gaussChan {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : PMat ι) (Z : Op ι) : Op ι :=
  ofChar (fun u => charFn Z (((omega ι).transpose * X.transpose * omega ι) *ᵥ u) *
    Complex.exp (-((u ⬝ᵥ (((omega ι).transpose * Y * omega ι) *ᵥ u)) / 4 : ℝ)))

/-- Fock coefficients of the coherent state `|y⟩ = D(y)|0⟩` (26)-(27):
`⟨n|y⟩ = Π_j e^{−|α_j(y)|²/2} α_j(y)^{n_j}/√(n_j!)`, i.e. `e^{−‖y‖²/4} Π_j α_j(y)^{n_j}/√(n_j!)`. -/
def coherent {ι : Type} [Fintype ι] (y : Phase ι) : Occ ι → ℂ :=
  fun n => ∏ j, (Real.exp (-(Complex.normSq (alphaC y j)) / 2) : ℂ) * alphaC y j ^ (n j) /
    (Real.sqrt (Nat.factorial (n j)) : ℂ)

/-- The coherent projector `|y⟩⟨y|`. -/
def coherentProj {ι : Type} [Fintype ι] (y : Phase ι) : Op ι :=
  fun n n' => coherent y n * star (coherent y n')

/-- The expectation `⟨v|Z|v⟩ = Σ_{n,n'} \overline{v_n} ⟨n|Z|n'⟩ v_{n'}`. -/
def braKet {ι : Type} (v : Occ ι → ℂ) (Z : Op ι) : ℂ :=
  ∑' n, ∑' n', star (v n) * Z n n' * v n'

/-- Total photon number `|n| = Σ_j n_j` of a Fock label. -/
def total {ι : Type} [Fintype ι] (n : Occ ι) : ℕ := ∑ j, n j

/-- The eigenvalue `(1 + |n|)^s` of `H^s = (I + N)^s` on `|n⟩` (14): `H` is diagonal in the
Fock basis. -/
def hWeight {ι : Type} [Fintype ι] (s : ℝ) (n : Occ ι) : ℝ := ((1 : ℝ) + total n) ^ s

/-- The expected value `Tr[X H^s] ∈ [0, +∞]` of the positive operator `H^s = (I + N)^s` on a
state `X`, (12): for `H^s` diagonal in the Fock basis it is `Σ_n (1+|n|)^s ⟨n|X|n⟩`, with value
`+∞` when the series diverges. -/
def moment {ι : Type} [Fintype ι] (X : Op ι) (s : ℝ) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (hWeight s n * (X n n).re)

/-- The sandwich `H^s X H^s` (Fock coefficients `(1+|n|)^s ⟨n|X|n'⟩ (1+|n'|)^s`). -/
def sandwich {ι : Type} [Fintype ι] (s : ℝ) (X : Op ι) : Op ι :=
  fun n n' => (hWeight s n : ℂ) * X n n' * (hWeight s n' : ℂ)

/-- The weighted trace norm `‖X‖₁^{(α)} = ‖H^{α/2} X H^{α/2}‖₁` (p. 11), in `[0, ∞]`. -/
def wNorm {ι : Type} [Fintype ι] (α : ℝ) (X : Op ι) : ℝ≥0∞ := traceSize (sandwich (α / 2) X)

/-- Hilbert–Schmidt norm `‖X‖₂ = (Σ_{n,n'} |⟨n|X|n'⟩|²)^{1/2}` in `[0, ∞]`. -/
def hsNorm {ι : Type} (X : Op ι) : ℝ≥0∞ :=
  (∑' p : Occ ι × Occ ι, (‖X p.1 p.2‖₊ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2)

/-- `X` is a bounded operator of norm at most `1` (`‖X‖_∞ ≤ 1`): every finite matrix element
`⟨v|X|w⟩` of finitely supported vectors satisfies `|⟨v|X|w⟩| ≤ ‖v‖‖w‖`. -/
def IsContraction {ι : Type} (X : Op ι) : Prop :=
  ∀ (s : Finset (Occ ι)) (v w : Occ ι → ℂ),
    ‖∑ n ∈ s, ∑ n' ∈ s, star (v n) * X n n' * w n'‖ ≤
      Real.sqrt (∑ n ∈ s, ‖v n‖ ^ 2) * Real.sqrt (∑ n ∈ s, ‖w n‖ ^ 2)

/-- `X` is Hermitian (self-adjoint coefficient array). -/
def IsHermitianOp {ι : Type} (X : Op ι) : Prop := ∀ n n', X n' n = star (X n n')

/-! ## Regions and reduced states -/

/-- Join a Fock label on the region `A` and one on its complement into a label of all modes. -/
def joinOcc {m : ℕ} (A : Finset (Fin m)) (u : Occ A) (w : Occ {j : Fin m // j ∉ A}) :
    Occ (Fin m) :=
  fun j => if h : j ∈ A then u ⟨j, h⟩ else w ⟨j, h⟩

/-- The reduced state `ρ_A = Tr_{A^c} ρ` on the modes of the region `A`. -/
def reduce {m : ℕ} (A : Finset (Fin m)) (ρ : Op (Fin m)) : Op A :=
  fun u v => ∑' w : Occ {j : Fin m // j ∉ A}, ρ (joinOcc A u w) (joinOcc A v w)

/-- The phase-space point `(u_A, 0) ∈ ℝ^{2m}` of a point `u_A ∈ ℝ^{2|A|}` of the region `A`
(zero on the coordinates of the other modes), as in (68). -/
def embedPhase {m : ℕ} (A : Finset (Fin m)) (u : Phase A) : Phase (Fin m) :=
  fun k => match k with
    | Sum.inl j => if h : j ∈ A then u (Sum.inl ⟨j, h⟩) else 0
    | Sum.inr j => if h : j ∈ A then u (Sum.inr ⟨j, h⟩) else 0

/-- The restriction `x_A ∈ ℝ^{2|A|}` of a phase-space point `x ∈ ℝ^{2m}` to the region `A`. -/
def restrictPhase {m : ℕ} (A : Finset (Fin m)) (x : Phase (Fin m)) : Phase A :=
  fun k => match k with
    | Sum.inl j => x (Sum.inl j.1)
    | Sum.inr j => x (Sum.inr j.1)

/-! ## Schwartz operators (p. 8) -/

/-- `Z ∈ 𝔖(ℋ)`: a trace-class operator whose characteristic function is a Schwartz function
on `ℝ^{2m}`. -/
def IsSchwartzOp {ι : Type} [Fintype ι] (Z : Op ι) : Prop :=
  IsTraceClass Z ∧ ∃ f : SchwartzMap (Phase ι) ℂ, ∀ x, f x = charFn Z x

/-- `Z ∈ 𝔖(ℋ)₀`: a Schwartz operator whose characteristic function is compactly supported. -/
def IsSchwartzOp0 {ι : Type} [Fintype ι] (Z : Op ι) : Prop :=
  IsSchwartzOp Z ∧ HasCompactSupport (charFn Z)

/-! ## Thermal states and the white-noise channel (39)-(42) -/

/-- The `m`-mode thermal state `τ_ν^{⊗m}` (42): diagonal with entries
`Π_j (ν+1)^{−1} (ν/(ν+1))^{n_j}`. -/
def thermal {ι : Type} [Fintype ι] (ν : ℝ) : Op ι :=
  fun n n' => if n = n' then
    ((∏ j, (1 / (ν + 1)) * (ν / (ν + 1)) ^ (n j) : ℝ) : ℂ) else 0

/-- The Gaussian white-noise channel `𝒩_λ(Z) = ∫ d^{2m}x/(2πλ)^m e^{−‖x‖²/(2λ)} D(x) Z D(−x)`
(39), entrywise in the Fock basis. -/
def noiseChan {ι : Type} [Fintype ι] (lam : ℝ) (Z : Op ι) : Op ι :=
  fun n n' => (((2 * Real.pi * lam) ^ Fintype.card ι : ℝ) : ℂ)⁻¹ *
    ∫ x, (Real.exp (-(sqNorm x) / (2 * lam)) : ℂ) * opMul (opMul (disp x) Z) (disp (-x)) n n'

end CVShadowTomo


