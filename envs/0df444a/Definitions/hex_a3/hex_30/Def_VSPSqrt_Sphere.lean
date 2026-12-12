-- Prove2me | Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere
-- name    : VSPSqrt_Sphere
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T19:35:50.839605+00:00
-- url     : https://prove2.me/theorems/a330c17a-78e2-5dae-9b64-a73117267668
-- title:
--   Spherical laws, subspace transforms, $\mathrm{Adv}$, zonal kernels $K_k$, $\mathfrak a_k$ and the map $G\mapsto H(G)$
-- statement:
--   Let $n\ge2$.
--
--   1. For a subspace $V\subseteq\mathbb R^n$, $\sigma_V$ is the uniform law on $S^{n-1}\cap V$, realized as the law of $P_Vg/|P_Vg|$ for $g\sim\gamma_n$. In particular $\sigma_{\rm u}=\sigma_{\mathbb R^n}$.
--   2. $\nu$ is the Haar law on half-dimensional subspaces, realized as the law of the span of $n/2$ independent standard Gaussian vectors. Set $\mu_0=\sigma_{\rm u}\otimes\nu$.
--   3. The subspace transforms are $\mathcal Rf(H)=\int f\,d\sigma_H$ and $\mathcal R^-f(H)=\mathcal Rf(H^\perp)$.
--   4. For an output $\psi(x,H)$, $\mathbb E_{\mu_\pm}\psi$ averages $\psi$ over $H\sim\nu$ and then over $x\sim\sigma_H$ (for $+$) or $x\sim\sigma_{H^\perp}$ (for $-$). The advantage is
--   $$\mathrm{Adv}(\psi)=\frac{\mathbb E_{\mu_+}\psi-\mathbb E_{\mu_-}\psi}{4}.$$
--   5. Put $\lambda=(n-2)/4$ and $S_H=2P_H-I$. The Gegenbauer polynomial is
--   $$C^\lambda_k(t)=\sum_{j\le k/2}(-1)^j\frac{(\lambda)_{k-j}}{j!\,(k-2j)!}(2t)^{k-2j}.$$
--   The zonal kernels and coefficients are
--   $$K_0=1,\qquad K_k(x,H)=\frac{\lambda+k}{\lambda}C^\lambda_k(x^TS_Hx),\qquad \mathfrak a_k=\frac{(1/2)_k}{((n-1)/2)_k},$$
--   with $(z)_k=z(z+1)\cdots(z+k-1)$.
--   6. A function $h$ is a **spherical harmonic of degree $j$** if on $S^{n-1}$ it agrees with a homogeneous harmonic polynomial of degree $j$.
--   7. $X=Y/|Y|$. $H(G)$ is the span of the eigenvectors of the symmetric matrix $G$ for its $n/2$ largest eigenvalues.
--
--   These define the spherical side of the reduction: Lemmas 3.2–3.5.
--
--   **Formalization Note.**
--   - $H(G)$ is the sum of the eigenspaces with eigenvalue at least the $(n/2)$-th largest. Ties make it larger than $n/2$-dimensional, but only on a null set; this is the paper's "fixed Borel convention".
--   - $\mathcal R f$ is a Bochner integral, which is $0$ for non-integrable $f$. The theorems apply it only to polynomials.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 2.1, p. 5 (σ_u, ν, μ_0, μ_±, Adv); Section 3.1, eq. (3.2), p. 7 (λ, S_H, K_k, a_k, R, R^-); Section 3.2, p. 9 (X = Y/|Y|, H(G))

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

/-!
# Spherical side: uniform laws, Haar subspaces, promise laws, Radon transforms,
# spherical harmonics, the kernels `K_k` and the Gaussian lift

Source: C. Wang, *Tight Bounds on the Randomized Communication Complexity of
Vector-in-Subspace*, Section 2.1 (`σ_u`, `ν`, `μ_0`, `μ_±`, `Adv`), Section 3.1
(eq. (3.1): `λ`, `S_H`, `K_k`, `𝔞_k`, `𝓡`, `𝓡^-`) and Section 3.2 (`X = Y/|Y|`, `H(G)`).
-/

namespace VSPSqrt

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The uniform probability measure `σ_V` on the unit sphere of the subspace `V`, realized
as the law of `P_V g / |P_V g|` for `g ∼ γ_n` and viewed as a measure on `S^{n-1}`. -/
noncomputable def sphereLaw (n : ℕ) (V : Submodule ℝ (Vec n)) : Measure (Sphere n) :=
  ((gaussVec n).map (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g)).comap
    Subtype.val

/-- `σ_u`, the uniform probability measure on `S^{n-1}`. -/
noncomputable def sigmaU (n : ℕ) : Measure (Sphere n) := sphereLaw n ⊤

/-- `ν`, the Haar (orthogonally invariant) probability measure on `n/2`-dimensional
subspaces, realized as the law of the span of `n/2` independent standard Gaussian vectors. -/
noncomputable def grassLaw (n : ℕ) : Measure (Submodule ℝ (Vec n)) :=
  (Measure.pi fun _ : Fin (n / 2) => gaussVec n).map
    (fun g => Submodule.span ℝ (Set.range g))

/-- `μ_0 = σ_u ⊗ ν`, the product reference law of `(x, H)`. -/
noncomputable def mu0 (n : ℕ) : Measure (Sphere n × Submodule ℝ (Vec n)) :=
  (sigmaU n).prod (grassLaw n)

/-- The subspace transform `𝓡 f(H) = ∫_{S^{n-1} ∩ H} f dσ_H`. -/
noncomputable def radon (n : ℕ) (f : Vec n → ℝ) (H : Submodule ℝ (Vec n)) : ℝ :=
  ∫ x, f x ∂(sphereLaw n H)

/-- `𝓡^- f(H) = 𝓡 f(H^⊥)`. -/
noncomputable def radonPerp (n : ℕ) (f : Vec n → ℝ) (H : Submodule ℝ (Vec n)) : ℝ :=
  radon n f Hᗮ

/-- `𝔼_{μ_+} ψ` (for `yes = true`) or `𝔼_{μ_-} ψ` (for `yes = false`): first `H ∼ ν`, then
`x` uniform on `S^{n-1} ∩ H` or on `S^{n-1} ∩ H^⊥`. -/
noncomputable def promiseMean (n : ℕ) (yes : Bool) (ψ : Sphere n × Submodule ℝ (Vec n) → ℝ) :
    ℝ :=
  ∫ H, ∫ x, ψ (x, H) ∂(sphereLaw n (if yes then H else Hᗮ)) ∂(grassLaw n)

/-- `Adv(ψ) = (𝔼_{μ_+} ψ - 𝔼_{μ_-} ψ) / 4` for an output `ψ ∈ {-1, 1}` (`+1` meaning `x ∈ H`). -/
noncomputable def adv (n : ℕ) (ψ : Sphere n × Submodule ℝ (Vec n) → ℝ) : ℝ :=
  (promiseMean n true ψ - promiseMean n false ψ) / 4

/-- The Gegenbauer polynomial
`C_k^λ(t) = ∑_{j ≤ k/2} (-1)^j (λ)_{k-j} / (j! (k-2j)!) (2t)^{k-2j}`, with the rising
factorial `(λ)_m = λ(λ+1)⋯(λ+m-1)`. -/
noncomputable def gegenbauer (k : ℕ) (lam t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    (-1 : ℝ) ^ j * (ascPochhammer ℝ (k - j)).eval lam /
      ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) * (2 * t) ^ (k - 2 * j)

/-- `λ = (n - 2)/4`. -/
noncomputable def lamN (n : ℕ) : ℝ := ((n : ℝ) - 2) / 4

/-- `x^T S_H x` with `S_H = 2 P_H - I`. -/
noncomputable def reflForm (n : ℕ) (H : Submodule ℝ (Vec n)) (x : Vec n) : ℝ :=
  inner ℝ x ((2 : ℝ) • H.starProjection x - x)

/-- The kernels of eq. (3.1): `K_0 = 1` and `K_k(x, H) = ((λ+k)/λ) C_k^λ(x^T S_H x)` for
`k ≥ 1`. -/
noncomputable def Kk (n k : ℕ) (x : Vec n) (H : Submodule ℝ (Vec n)) : ℝ :=
  if k = 0 then 1 else (lamN n + k) / lamN n * gegenbauer k (lamN n) (reflForm n H x)

/-- `𝔞_k = (1/2)_k / ((n-1)/2)_k` (eq. (3.1)). -/
noncomputable def aCoef (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval (((n : ℝ) - 1) / 2)

/-- The Laplacian `∑_i ∂_i² p` of a real polynomial in `n` variables. -/
noncomputable def laplacianPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)

/-- `h` is a spherical harmonic of degree `j`: on the unit sphere it agrees with a
homogeneous harmonic polynomial of degree `j`. -/
def IsSphericalHarmonic (n j : ℕ) (h : Vec n → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous j ∧ laplacianPoly p = 0 ∧
    ∀ x : Vec n, ‖x‖ = 1 → h x = MvPolynomial.eval (fun i => x i) p

/-- The direction `X = Y/|Y|` of a Gaussian vector (`0` at `Y = 0`, a null event). -/
noncomputable def direction {n : ℕ} (y : Vec n) : Vec n := ‖y‖⁻¹ • y

/-- `H(G)`: for a symmetric matrix `G`, the span of the eigenvectors whose eigenvalues are at
least the `(n/2)`-th largest eigenvalue. Without a tie at that eigenvalue (an event of full
GOE probability) this is the span of the eigenvectors of the largest `n/2` eigenvalues.
For a non-symmetric matrix, or `n < 2`, it is `{0}`. -/
noncomputable def topHalf (n : ℕ) (G : Mat n) : Submodule ℝ (Vec n) :=
  if h : G.IsHermitian ∧ 0 < n / 2 then
    ⨆ (μ : ℝ) (_ : h.1.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ ≤ μ),
      Module.End.eigenspace (Matrix.toEuclideanLin G) μ
  else ⊥

end VSPSqrt


