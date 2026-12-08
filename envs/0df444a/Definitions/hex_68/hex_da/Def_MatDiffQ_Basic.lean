-- Prove2me | Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
-- name    : MatDiffQ_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:39:02.511474+00:00
-- url     : https://prove2.me/theorems/68dae70a-383f-50ec-a57c-e868a0e7df39
-- title:
--   Linear-algebra objects: log-norm, X(t) of Eq. (2), history vectors, N_A, N_ξA, I_C, I, Ĩ_C, V_A, the system matrix 𝒜, A_θ, U_θ
-- statement:
--   The objects of arXiv:2605.16195v1 the statements are written in, for complex matrices indexed by a finite set ($N\times N$).
--
--   * $\|M\|$ is the spectral norm, $\|v\|$ the Euclidean norm, $\langle u|M|v\rangle=u^\dagger Mv$, $e^M$ the matrix exponential.
--   * `LogNormLE Y ξ`: $\xi$ is an upper bound on the log-norm of $Y$, the largest eigenvalue of $(Y+Y^\dagger)/2$, i.e. $\mathrm{Re}\langle x|Y|x\rangle\le\xi\|x\|^2$ for all $x$ (p. 2). `logNorm Y` is that eigenvalue (maximum of $\mathrm{Re}\langle x|Y|x\rangle$ over unit $x$).
--   * $\ell(x)=\max\{1,\ln x\}$, the logarithm of every complexity bound.
--   * **Eq. (2)**: $X(t)=\int_0^t ds\,e^{(t-s)A^\dagger}Ce^{(t-s)B}+e^{tA^\dagger}De^{tB}$ (matrix integrals entrywise).
--   * $\max_{s\in[0,t]}\|e^{sY}\|$, $\int_0^t\|e^{sY}\|ds$, $\int_0^te^{2s\xi}ds$.
--   * History vector $\sum_{m<M}|m\rangle e^{tmA/M}x+\sum_{m=M}^{M+R-1}|m\rangle e^{tA}x$ (p. 3), $N_A=\sum_{m<M}\|e^{tmA/M}x\|^2+R\|e^{tA}x\|^2$ (p. 10), $N_{\xi A}=\sum_{m<M}e^{2tm\xi/M}+Re^{2t\xi}$ (A54).
--   * $I_C=\int_0^h d\tau\,e^{\tau A^\dagger}Ce^{\tau B}$; $I=\sum_{m<M}|m\rangle\langle m|\otimes I_C+\sum_{m=M}^{M+R-1}|m\rangle\langle m|\otimes D/R$ with $h=t/M$ (Eq. (8)); $\tilde I_C=\sum_{p,q\le K}(A^\dagger)^pCB^qh^{p+q+1}/(p!q!(p+q+1))$ (A64) and its constant $\lambda_{\tilde I_C}=\sum_{p,q\le K}a^pcb^qh^{p+q+1}/(p!q!(p+q+1))$ (A75).
--   * $V_A=\sum_{m<M}|m\rangle\langle m|\otimes e^{t(m/M)(A-\xi 1)}+\sum_{m=M}^{M+R-1}|m\rangle\langle m|\otimes e^{t(A-\xi1)}$ (A40).
--   * $V=\sum_{k\le K}(hA)^k/k!$ (A15) and the block matrix $\mathcal A$ of (A14): identity diagonal blocks, $-V$ in the subdiagonal blocks $(n+1,n)$ with $n<M$, $-1$ in those with $n\ge M$, zero elsewhere (as in the example (A17)).
--   * $A_\theta=-\sin\theta|0\rangle\langle0|-\sum_{n\ne0}|n\rangle\langle n|$ and $U_\theta=\exp(i\theta|0\rangle\langle0|)$ (Appendix E).
--
--   **Formalization Note** (A14) prints "$-V$ if $m=n+1$ and $n\le M$"; the example (A17) and the inverse (A19)-(A20) put $-V$ in the first $M$ subdiagonal blocks only, which is what `sysMat` does. (A80) indexes $I_{C,D}$ by $0..M$ and $M+1..M+R$; Eq. (8)'s indexing $0..M-1$, $M..M+R-1$ is used.
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Eq. (2), p. 2; Eqs. (7)-(9), p. 3; (A4), p. 10; (A14)-(A17), pp. 11-12; (A40), p. 16; (A54), p. 18; (A64), (A75), pp. 19-21; Appendix E, pp. 51-53

import Mathlib

/-!
Simon, Berry, Somma, *Efficient quantum algorithm for linear matrix differential equations and
applications to open quantum systems*, arXiv:2605.16195v1 — the linear-algebra objects.

* the spectral norm, the Euclidean norm, `⟨u|M|v⟩`, the matrix exponential (p. 2);
* the log-norm `λ_max((Y + Y†)/2)` (p. 2, p. 16) and the hypothesis "`ξ` upper bounds the log-norm";
* `ℓ(x) = max{1, ln x}`, the logarithm used in every complexity bound;
* the solution `X(t)` of Eq. (1), in the closed form Eq. (2) (p. 2);
* the history vectors, `N_A`, `N_{ξA}`, `I_C`, `I` / `I_{C,D}` (Eqs. (7)-(9), p. 3; (A3)-(A4),
  p. 9-10; (A54), p. 18; (A80), p. 21), `Ĩ_C` (A64), the controlled evolution `V_A` (A40) and the
  linear system matrix `𝒜` of (A14)/(A17) (pp. 11-12);
* the lower-bound instances `A_θ` and `U_θ` of Appendix E (pp. 51-53).

Matrix-valued integrals are taken entrywise (the Bochner integral of a matrix-valued function is
the matrix of the entrywise integrals).
-/

namespace MatDiffQ

open scoped Matrix

section Basic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The spectral norm (largest singular value, the `ℓ²` operator norm) of a complex matrix. -/
noncomputable def specNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

/-- The Euclidean norm `‖v‖ = (∑ᵢ |vᵢ|²)^{1/2}` of a complex vector. -/
noncomputable def vnorm (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- `⟨u|M|v⟩ = u† M v` (antilinear in `u`). -/
def braket (u : ι → ℂ) (M : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ := star u ⬝ᵥ (M *ᵥ v)

/-- The matrix exponential `e^M`. -/
noncomputable def mexp (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := NormedSpace.exp M

/-- `ξ` is an upper bound on the log-norm of `Y`, i.e. on the largest eigenvalue of
`(Y + Y†)/2`: `Re ⟨x|Y|x⟩ ≤ ξ ‖x‖²` for every vector `x` (p. 2, p. 16). -/
def LogNormLE (Y : Matrix ι ι ℂ) (ξ : ℝ) : Prop :=
  ∀ x : ι → ℂ, (braket x Y x).re ≤ ξ * vnorm x ^ 2

/-- The log-norm of `Y`: the largest eigenvalue of the Hermitian matrix `(Y + Y†)/2`, i.e. the
maximum of `Re ⟨x|Y|x⟩` over unit vectors `x` (p. 2). (The set is nonempty and bounded when
`ι` is nonempty.) -/
noncomputable def logNorm (Y : Matrix ι ι ℂ) : ℝ :=
  sSup ((fun x : ι → ℂ => (braket x Y x).re) '' {x | vnorm x = 1})

/-- `ℓ(x) = max{1, ln x}`: every `log x` in a complexity bound of the paper is read as `ℓ(x)`
(so that `log log x` is `ℓ(ℓ(x))` and never vanishes). -/
noncomputable def ell (x : ℝ) : ℝ := max 1 (Real.log x)

/-- The entrywise integral `∫_a^b f(s) ds` of a matrix-valued function. -/
noncomputable def matInt {m n : Type} (f : ℝ → Matrix m n ℂ) (a b : ℝ) : Matrix m n ℂ :=
  fun i j => ∫ s in a..b, f s i j

/-- `e^{sY}` for real `s`. -/
noncomputable def expT (s : ℝ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ := mexp ((s : ℂ) • Y)

/-- **Eq. (2)** (p. 2): the solution of `dX/dt = A†X + XB + C`, `X(0) = D` (Eq. (1)) for
time-independent `A, B`,
`X(t) = ∫₀ᵗ ds e^{(t−s)A†} C e^{(t−s)B} + e^{tA†} D e^{tB}`. -/
noncomputable def solX (A B C D : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  matInt (fun s => expT (t - s) Aᴴ * C * expT (t - s) B) 0 t + expT t Aᴴ * D * expT t B

/-- `max_{s ∈ [0,t]} ‖e^{sY}‖` (a maximum of a continuous function on a compact interval). -/
noncomputable def maxExpNorm (Y : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  sSup ((fun s => specNorm (expT s Y)) '' Set.Icc 0 t)

/-- `∫₀ᵗ ds ‖e^{sY}‖`. -/
noncomputable def intExpNorm (Y : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, specNorm (expT s Y)

/-- `∫₀ᵗ ds e^{2sξ}`. -/
noncomputable def intExp2 (ξ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (2 * s * ξ)

end Basic

section History

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The (unnormalized) **history vector** (p. 3; (A3), p. 9) on the clock register
`{0, …, M+R−1}` ⊗ system:
`∑_{m<M} |m⟩ e^{tmA/M} x + ∑_{m=M}^{M+R−1} |m⟩ e^{tA} x`. -/
noncomputable def histVec (A : Matrix ι ι ℂ) (t : ℝ) (M R : ℕ) (x : ι → ℂ) :
    Fin (M + R) × ι → ℂ :=
  fun p => if (p.1 : ℕ) < M then (expT (t * p.1 / M) A *ᵥ x) p.2 else (expT t A *ᵥ x) p.2

/-- `N_A = ∑_{m<M} ‖e^{tmA/M} x‖² + R ‖e^{tA} x‖²` (p. 10), the squared norm of `histVec`. -/
noncomputable def normHist (A : Matrix ι ι ℂ) (t : ℝ) (M R : ℕ) (x : ι → ℂ) : ℝ :=
  ∑ m ∈ Finset.range M, vnorm (expT (t * m / M) A *ᵥ x) ^ 2 + R * vnorm (expT t A *ᵥ x) ^ 2

/-- `N_{ξA} = ∑_{m<M} e^{2tmξ/M} + R e^{2tξ}` ((A54), p. 18). -/
noncomputable def normXi (ξ t : ℝ) (M R : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, Real.exp (2 * t * m * ξ / M) + R * Real.exp (2 * t * ξ)

/-- `I_C = ∫₀ʰ dτ e^{τA†} C e^{τB}` (p. 3; equivalently `∫₀ʰ dτ e^{(h−τ)A†} C e^{(h−τ)B}`,
(A63), p. 19). -/
noncomputable def ICmat (A B C : Matrix ι ι ℂ) (h : ℝ) : Matrix ι ι ℂ :=
  matInt (fun τ => expT τ Aᴴ * C * expT τ B) 0 h

/-- **Eq. (8)** (p. 3), `I = I_{C,D}` of (A80) with the indexing of Eq. (8):
`∑_{m<M} |m⟩⟨m| ⊗ I_C + ∑_{m=M}^{M+R−1} |m⟩⟨m| ⊗ D/R`, `I_C` taken with `h = t/M`. -/
noncomputable def Ibig (A B C D : Matrix ι ι ℂ) (t : ℝ) (M R : ℕ) :
    Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ :=
  fun p q => if p.1 = q.1 then
    (if (p.1 : ℕ) < M then ICmat A B C (t / M) p.2 q.2 else D p.2 q.2 / R) else 0

/-- `Ĩ_C = ∑_{p,q=0}^{K} (A†)^p C B^q h^{p+q+1} / (p! q! (p+q+1))` ((A64), p. 19). -/
noncomputable def ICtilde (A B C : Matrix ι ι ℂ) (h : ℝ) (K : ℕ) : Matrix ι ι ℂ :=
  ∑ p ∈ Finset.range (K + 1), ∑ q ∈ Finset.range (K + 1),
    ((h ^ (p + q + 1) / ((p.factorial : ℝ) * q.factorial * (p + q + 1)) : ℝ) : ℂ) •
      (Aᴴ ^ p * C * B ^ q)

/-- The block-encoding constant `λ_{Ĩ_C} = ∑_{p,q=0}^{K} a^p c b^q h^{p+q+1}/(p! q! (p+q+1))`
((A75), p. 21). -/
noncomputable def lamICtilde (a b c h : ℝ) (K : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (K + 1), ∑ q ∈ Finset.range (K + 1),
    a ^ p * c * b ^ q * h ^ (p + q + 1) / ((p.factorial : ℝ) * q.factorial * (p + q + 1))

/-- The controlled evolution **(A40)** (p. 16),
`V_A = ∑_{m<M} |m⟩⟨m| ⊗ e^{t(m/M)(A−ξ1)} + ∑_{m=M}^{M+R−1} |m⟩⟨m| ⊗ e^{t(A−ξ1)}`. -/
noncomputable def VAmat (A : Matrix ι ι ℂ) (ξ t : ℝ) (M R : ℕ) :
    Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ :=
  fun p q => if p.1 = q.1 then
    (if (p.1 : ℕ) < M then expT (t * p.1 / M) (A - (ξ : ℂ) • 1) p.2 q.2
      else expT t (A - (ξ : ℂ) • 1) p.2 q.2) else 0

/-- The truncated Taylor series `V = ∑_{k=0}^{K} (hA)^k / k!` ((A15), p. 12). -/
noncomputable def taylorV (A : Matrix ι ι ℂ) (h : ℝ) (K : ℕ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • (((h : ℂ) • A) ^ k)

/-- The linear system matrix `𝒜` of **(A14)** (pp. 11-12), `L = M + R` blocks: identity
diagonal blocks, `−V` on the first `M` subdiagonal blocks (`m = n+1`, `n < M`, as in the
example (A17)), `−1` on the remaining subdiagonal blocks, `0` elsewhere. -/
noncomputable def sysMat (A : Matrix ι ι ℂ) (h : ℝ) (K M R : ℕ) :
    Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ :=
  fun p q =>
    if p.1 = q.1 then (1 : Matrix ι ι ℂ) p.2 q.2
    else if (p.1 : ℕ) = q.1 + 1 then
      (if (q.1 : ℕ) < M then -(taylorV A h K) p.2 q.2 else -(1 : Matrix ι ι ℂ) p.2 q.2)
    else 0

end History

section LowerBound

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The lower-bound instance of Lemma 24 (p. 52): `A_θ = −sin θ |0⟩⟨0| − ∑_{n≠0} |n⟩⟨n|`,
for a distinguished basis index `i₀` (the paper's `|0⟩`). -/
noncomputable def Atheta (i₀ : ι) (θ : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if i = i₀ then -(Real.sin θ : ℂ) else -1

/-- The diagonal unitary of Claim 23 (p. 51): `U_θ = exp(iθ |0⟩⟨0|)`
(`e^{iθ}` on `|0⟩`, `1` elsewhere). -/
noncomputable def Utheta (i₀ : ι) (θ : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if i = i₀ then Complex.exp (Complex.I * θ) else 1

end LowerBound

end MatDiffQ


