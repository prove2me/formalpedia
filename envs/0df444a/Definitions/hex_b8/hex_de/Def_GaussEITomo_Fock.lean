-- Prove2me | Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock
-- name    : GaussEITomo_Fock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:53.07213+00:00
-- url     : https://prove2.me/theorems/b8de4e28-c113-5206-a23c-2f2304b56b05
-- title:
--   Quadrature operators, trace-norm derivatives, Fock transpose, Gaussian unitaries, beam splitter, homodyne and heterodyne laws
-- statement:
--   Operators on the $n$-mode Fock space $\ell^2(\mathbb N^n)$ are matrices in the Fock basis.
--
--   1. $a_j|m\rangle=\sqrt{m_j}|m-e_j\rangle$, $a_j^\dagger|m\rangle=\sqrt{m_j+1}|m+e_j\rangle$ (S4)-(S5); $\hat x_j=(a_j+a_j^\dagger)/\sqrt2$, $\hat p_j=(a_j-a_j^\dagger)/(\sqrt2 i)$ (S7). Products $AB$ and commutators $[A,B]=AB-BA$ of Fock matrices are taken entrywise, $(AB)_{uv}=\sum_wA_{uw}B_{wv}$.
--   2. A family $\alpha\mapsto f(\alpha)$ of operators is differentiable at $\alpha=0$ in trace norm with derivative $\Delta$ if $\|(f(\alpha)-f(0))/\alpha-\Delta\|_1\to0$ as $\alpha\to0$ ($\alpha\ne0$), resp. as $\alpha\to0^+$ (right derivative).
--   3. $\rho^{\mathsf T}$ is the transpose in the Fock basis.
--   4. $\sigma=U_S\rho U_S^\dagger$ for the Gaussian unitary of $S$ ($U_S^\dagger\hat RU_S=S\hat R$, (S23)) means $\chi_\sigma(\xi)=\chi_\rho(S^{\mathsf T}\xi)$ for all $\xi$, where $\chi_\rho(\xi)=\mathrm{Tr}[\rho e^{i\xi\cdot\hat R}]$.
--   5. The balanced beam splitter $B=H\otimes\mathbb 1_{2n}$, $H=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ (S27), acts on $2n$ modes (arm 1: modes $1..n$, arm 2: modes $n+1..2n$) and mixes mode $j$ of arm 1 with mode $j$ of arm 2: $m'=\frac1{\sqrt2}(m_1+m_2,m_1-m_2)$ (S32).
--   6. The homodyne law of a $2n$-mode state $\tau$ for $\hat x_1,\dots,\hat x_n$ on arm 1 and $\hat p_{n+1},\dots,\hat p_{2n}$ on arm 2 is the probability measure $\mu$ of $(x_1,p_2)$ with $\int e^{i(\xi_x\cdot x_1+\xi_p\cdot p_2)}d\mu=\mathrm{Tr}[\tau e^{i(\xi_x\cdot\hat x^{(1)}+\xi_p\cdot\hat p^{(2)})}]$; the outcome is stored interleaved, so that $r=\sqrt2(x_1,p_2)\in\mathbb R^{2n}$ is indexed like a first moment.
--   7. The heterodyne law of $\rho$ is the published Husimi law $(2\pi)^{-n}\langle\alpha|\rho|\alpha\rangle\,d^{2n}r$, $\alpha_j=(r_{x_j}+ir_{p_j})/\sqrt2$, re-indexed to interleaved coordinates; on $\rho(V,m)$ it is $N(m,(V+\mathbb 1)/2)$ (S26).
--
--   **Formalization Note** The measured quadratures commute, so their joint outcome law is the probability measure whose characteristic function is that of the state at the measured quadratures; a probability measure is determined by its characteristic function, and a state by its characteristic function, so items 4 and 6 determine $\sigma$ and $\mu$ uniquely.
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Sec. I, Eqs. (S4)-(S8), (S23), (S26)-(S27), pp. 12-15; Lemma 6, p. 15; Lemma 16, p. 31

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_aa.hex_31.Def_BosonicLearn_heterodyneLaw

open MeasureTheory Filter
open scoped Topology ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel InterleavedQuadrature oscillatorCharacteristic)

namespace GaussEITomo

/-!
# Operators on the n-mode Fock space, Gaussian unitaries, beam splitter and measurements

Bittel, Mele, Eisert, Mele, *Energy-independent tomography of Gaussian states*,
arXiv:2508.14979v2, Sec. I, pp. 11-15.

Operators on the Fock space `H = ℓ²(ℕⁿ)` are coefficient arrays in the Fock basis, the
published `OscillatorKernel I = Matrix (Occupation I) (Occupation I) ℂ`, `Occupation I = I → ℕ`.
The trace norm is the published `traceSize` (nuclear norm, `∞` off the trace class).

* `annihilation j`, `creation j` — `a_j |m⟩ = √m_j |m − e_j⟩`, `a_j† |m⟩ = √(m_j+1) |m + e_j⟩`
  (S4)-(S5); `quadOp k` — `x̂_j = (a_j + a_j†)/√2`, `p̂_j = (a_j − a_j†)/(√2 i)` (S7), in the
  interleaved order `R̂ = (x̂₁, p̂₁, …)` (S8). These are unbounded; their Fock matrices have at
  most two nonzero entries per row and column.
* `kmul A B` — the matrix product `(AB)_{uv} = ∑_w A_{uw} B_{wv}` of Fock arrays (a finite sum
  whenever one factor is a quadrature); `kcomm A B = AB − BA`, so `[R̂_k, ρ]` is `kcomm (quadOp k) ρ`.
* `HasTraceNormDeriv f Δ` / `HasTraceNormRightDeriv f Δ` — `α ↦ f α` is differentiable at `α = 0`
  in trace norm (two-sided / from the right), with derivative `Δ`:
  `‖(f α − f 0)/α − Δ‖₁ → 0`.
* `fockTranspose ρ` — the transpose `ρᵀ` in the Fock basis (`x̂ᵀ = x̂`, `p̂ᵀ = −p̂`, p. 32).
* `IsGaussianUnitaryImage S ρ σ` — `σ = U_S ρ U_S†` for the Gaussian unitary of `S ∈ Sp(2n)`,
  `U_S† R̂ U_S = S R̂` (S23), expressed through characteristic functions
  `χ_σ(ξ) = Tr[σ e^{iξ·R̂}] = Tr[ρ U_S† e^{iξ·R̂} U_S] = χ_ρ(Sᵀξ)`.
* `beamSplitter n` — `B = H ⊗ 𝟙_{2n}`, `H = (1/√2)[[1, 1], [1, −1]]` (S27), on `2n` modes
  `Fin n ⊕ Fin n` (arm 1 = `inl`, arm 2 = `inr`): mode `j` of arm 1 is mixed with mode `j` of arm 2,
  `m′ = (1/√2)(m₁ + m₂, m₁ − m₂)` (S32).
* `IsHomodyneXPLaw τ μ` — `μ` is the joint outcome law of the homodyne measurement of
  `x̂₁, …, x̂ₙ` on arm 1 and `p̂_{n+1}, …, p̂_{2n}` on arm 2 of the `2n`-mode state `τ` (p. 14-15).
  The outcome `(x₁, p₂)` is stored interleaved, `y (j, 0) = (x₁)_j`, `y (j, 1) = (p₂)_j`, so that
  `r = √2 y` is the paper's `r = √2(x₁, p₂) ∈ ℝ²ⁿ` on which `𝟙ₙ ⊗ Z` acts as in (S28)-(S29).
* `hetLaw ρ` — the outcome law of heterodyne detection on `ρ` (p. 14), the published Husimi
  law `BosonicLearn.heterodyneLaw` re-indexed from grouped to interleaved coordinates.

**Formalization Note.** The homodyne law is characterised by its Fourier transform: the measured
quadratures commute, and the characteristic function of their joint spectral distribution in `τ`
is `ξ ↦ Tr[τ e^{i(∑_j ξ_{j0} x̂_{1,j} + ξ_{j1} p̂_{2,j})}]`, the characteristic function of `τ`
at the vector supported on the measured quadratures (`embedXP`). A probability measure is
determined by its characteristic function, so at most one `μ` qualifies. The Gaussian unitary is
likewise characterised by characteristic functions (a state is determined by its characteristic
function). `hetLaw` uses the published Husimi density with coherent amplitudes
`α_j = (β_{x,j} + iβ_{p,j})/√2` and `x̂ = (a + a†)/√2`, `p̂ = (a − a†)/(i√2)`, exactly the
paper's (S7); its outcome is the paper's `r` (on a Gaussian state, `r ∼ N(m, (V + 𝟙)/2)`, (S26)).
-/

open Classical in
/-- The annihilation operator `a_j`, `⟨u| a_j |v⟩ = √(v_j)` if `v = u + e_j` (S4). -/
noncomputable def annihilation {I : Type} [DecidableEq I] (j : I) : OscillatorKernel I :=
  fun u v => if v = Function.update u j (u j + 1) then ((Real.sqrt (v j : ℝ) : ℝ) : ℂ) else 0

/-- The creation operator `a_j† = (a_j)†` (S5). -/
noncomputable def creation {I : Type} [DecidableEq I] (j : I) : OscillatorKernel I :=
  fun u v => star (annihilation j v u)

/-- The quadrature `R̂_k`: `x̂_j = (a_j + a_j†)/√2` for `k = (j, 0)`, `p̂_j = (a_j − a_j†)/(√2 i)`
for `k = (j, 1)` (S7)-(S8). -/
noncomputable def quadOp {I : Type} [DecidableEq I] (k : InterleavedQuadrature I) :
    OscillatorKernel I :=
  fun u v => if k.2 = 0 then
      (annihilation k.1 u v + creation k.1 u v) / (Real.sqrt 2 : ℂ)
    else (annihilation k.1 u v - creation k.1 u v) / ((Real.sqrt 2 : ℂ) * Complex.I)

/-- The product of two Fock-basis arrays, `(AB)_{uv} = ∑_w A_{uw} B_{wv}`. -/
noncomputable def kmul {I : Type} (A B : OscillatorKernel I) : OscillatorKernel I :=
  fun u v => ∑' w, A u w * B w v

/-- The commutator `[A, B] = AB − BA` of Fock-basis arrays. -/
noncomputable def kcomm {I : Type} (A B : OscillatorKernel I) : OscillatorKernel I :=
  kmul A B - kmul B A

/-- `f` is differentiable at `α = 0` in trace norm with derivative `Δ` (two-sided limit). -/
def HasTraceNormDeriv {I : Type} (f : ℝ → OscillatorKernel I) (Δ : OscillatorKernel I) : Prop :=
  Tendsto (fun α : ℝ => traceSize (((α⁻¹ : ℝ) : ℂ) • (f α - f 0) - Δ)) (𝓝[≠] 0) (𝓝 0)

/-- `f` is differentiable from the right at `α = 0` in trace norm with derivative `Δ`. -/
def HasTraceNormRightDeriv {I : Type} (f : ℝ → OscillatorKernel I) (Δ : OscillatorKernel I) :
    Prop :=
  Tendsto (fun α : ℝ => traceSize (((α⁻¹ : ℝ) : ℂ) • (f α - f 0) - Δ)) (𝓝[>] 0) (𝓝 0)

/-- The transpose `ρᵀ` in the Fock basis (p. 31-32). -/
def fockTranspose {I : Type} (ρ : OscillatorKernel I) : OscillatorKernel I :=
  fun u v => ρ v u

/-- `σ = U_S ρ U_S†` for the Gaussian unitary `U_S` of `S` (S23): `χ_σ(ξ) = χ_ρ(Sᵀ ξ)` for every
`ξ`, where `χ_ρ(ξ) = Tr[ρ e^{iξ·R̂}]` is the published characteristic function. -/
def IsGaussianUnitaryImage {I : Type} [Fintype I]
    (S : Matrix (InterleavedQuadrature I) (InterleavedQuadrature I) ℝ)
    (ρ σ : OscillatorKernel I) : Prop :=
  ∀ ξ : InterleavedQuadrature I → ℝ,
    oscillatorCharacteristic σ ξ = oscillatorCharacteristic ρ (S.transpose.mulVec ξ)

/-- The balanced beam splitter `B = H ⊗ 𝟙_{2n}` on the `2n` modes `Fin n ⊕ Fin n` (S27), (S32):
`x′_{1,j} = (x_{1,j} + x_{2,j})/√2`, `x′_{2,j} = (x_{1,j} − x_{2,j})/√2`, and likewise for `p`. -/
noncomputable def beamSplitter (n : ℕ) :
    Matrix (InterleavedQuadrature (Fin n ⊕ Fin n)) (InterleavedQuadrature (Fin n ⊕ Fin n)) ℝ :=
  fun a b =>
    if a.2 = b.2 then
      match a.1, b.1 with
      | Sum.inl i, Sum.inl j => if i = j then 1 / Real.sqrt 2 else 0
      | Sum.inl i, Sum.inr j => if i = j then 1 / Real.sqrt 2 else 0
      | Sum.inr i, Sum.inl j => if i = j then 1 / Real.sqrt 2 else 0
      | Sum.inr i, Sum.inr j => if i = j then -1 / Real.sqrt 2 else 0
    else 0

/-- The vector on the `2n`-mode quadratures supported on `x̂_{1,j}` (weight `ξ (j, 0)`) and
`p̂_{2,j}` (weight `ξ (j, 1)`), the quadratures measured by the homodyne scheme. -/
def embedXP {n : ℕ} (ξ : InterleavedQuadrature (Fin n) → ℝ) :
    InterleavedQuadrature (Fin n ⊕ Fin n) → ℝ :=
  fun a => match a.1 with
    | Sum.inl j => if a.2 = 0 then ξ (j, 0) else 0
    | Sum.inr j => if a.2 = 1 then ξ (j, 1) else 0

/-- `μ` is the joint outcome law `(x₁, p₂)` of homodyne detection of `x̂₁, …, x̂ₙ` on arm 1 and
`p̂_{n+1}, …, p̂_{2n}` on arm 2 of the `2n`-mode state `τ` (p. 14-15), stored interleaved
(`y (j, 0) = (x₁)_j`, `y (j, 1) = (p₂)_j`): a probability measure whose characteristic function
is that of `τ` restricted to the measured (commuting) quadratures. -/
def IsHomodyneXPLaw {n : ℕ} (τ : OscillatorKernel (Fin n ⊕ Fin n))
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ ξ : InterleavedQuadrature (Fin n) → ℝ,
    ∫ y, Complex.exp (Complex.I * ((∑ a, ξ a * y a : ℝ) : ℂ)) ∂μ =
      oscillatorCharacteristic τ (embedXP ξ)

/-- The heterodyne outcome law of `ρ` on `ℝ²ⁿ` in the interleaved coordinates
`r = (x₁, p₁, …, xₙ, pₙ)`: the published Husimi law `BosonicLearn.heterodyneLaw` (grouped
coordinates `inl j = x_j`, `inr j = p_j`) pushed forward by the re-indexing. -/
noncomputable def hetLaw {n : ℕ} (ρ : OscillatorKernel (Fin n)) :
    Measure (InterleavedQuadrature (Fin n) → ℝ) :=
  (BosonicLearn.heterodyneLaw ρ).map
    (fun (β : EuclideanSpace ℝ (Fin n ⊕ Fin n)) a => WithLp.ofLp β (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1))

end GaussEITomo


