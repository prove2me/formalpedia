-- Prove2me | Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
-- name    : PlaceboDiscontinuity_Asymptotics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:50.736988+00:00
-- url     : https://prove2.me/theorems/8a08ed1a-8725-5d04-a0c9-c05ad61d655f
-- title:
--   Sampling, Assumptions 7-8, Appendix F limits, scores, Σ_x, V and V̂
-- statement:
--   The asymptotic framework of Section 5 and Appendices E-F: the observable design (density of $D$ and conditional law of $(Y,W,Z,A)$ given $D=d$), generation by the structural model, i.i.d. sampling, convergence in probability and in distribution to $N(0,V)$, the conditional moment functions, Assumptions 7a-d and 8, kernel constants $\gamma_{k,j}$, $\bar\gamma_{k,2}(\xi)$, one-sided limits at the cutoff, the population matrices $\Gamma_{\pm,1},\Gamma_{\pm,2},\Psi_{\pm,1},\Psi_{\pm,2}$, $\Omega_\pm$, $\Lambda_\pm$, bias terms $\eta_{\pm,IV}$, $\eta_{\pm,w_j}$, $e_{+,w}$, $\nu_+$, $\tau_{pdd}$, $\tau^y_{rdd}$, $\tau^w_{rdd}$, the left Cov limits and $\gamma_-$, the scores $X_{i,\pm}$, the variance limits $\Sigma_{x,\pm}$ (general $q$), $s_\pm$, $\hat s_\pm$, $V$, $\hat V$, the bandwidths $h_n=c_hn^{-1/5}$, $b_n=c_bn^{-1/5}$ and the conditions of Theorem 2.
-- source:
--   arXiv:2507.12693v2, Section 5 (pp. 25-29), Assumptions 7-8, Appendix E-F notation (pp. 50-71)

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

/-!
# Sampling, regularity conditions and the Appendix F objects (Singh–Stewart,
arXiv:2507.12693v2, Section 5, pp. 25-29; Appendices E-F, pp. 50-71)

**Formalization Note.**
* `Design q` is the law of the observables: the density `f_d` of `D` (Lebesgue) and, for every `d`
  (pointwise), the conditional law of `(Y, W, Z, A)` given `D = d`.  `Generates M O` says the design
  is the observable law of the structural model `M` (same cutoff, same conditional laws).
* The paper never states the sampling scheme; `IsIIDSample` reads it as i.i.d. copies of
  `(D, Y, W, Z, A)` (Hahn et al. 2001; the proofs use Chebyshev bounds for i.i.d. averages and a
  Lyapunov CLT for a triangular array, pp. 55, 66-69).  Estimators at sample size `n` use the first
  `n` observations and the bandwidths `h_n`, `b_n`.
* Convergence in probability and in distribution are stated with outer probabilities, so no
  measurability of the estimators is presupposed; `N(0, V)` is `gaussianReal 0 V` (degenerate when
  `V = 0`, then tested at `x ≠ 0`).
* One-sided limits at the cutoff ("evaluated at 0 for the one-sided limit", p. 58) are
  `limUnder` along `𝓝[>] 0` / `𝓝[<] 0` (`sideLim`); their existence is a separate hypothesis
  (`MeanLimits`, `BiasLimits`), since the paper uses them as defined quantities.
* The "−" analogues of Appendix F (p. 59: replace every "+" object, one-sided limit and weight by
  its "−" counterpart) use the left half-line: `γ^−_{k,j} = ∫_{-∞}^0 u^k K(u)^j du`, which is what
  the left weights `ω_{i,−}`, whose `(D_i − d*)/h` is negative, converge to.
* The second-moment limit `Σ_{x,±}` of Lemma F.11 is written entrywise for general `q`: entry
  `(c, c')` is `f_{d,±}(d*) ∫_{half-line} K_c(u)K_{c'}(u) p_c(u) p_{c'}(u) du · lim E[ε_c ε_{c'} ζ_c ζ_{c'} | D]`,
  with `K_c(u) = K(u)` (bandwidth `h`) or `K(ξu)` (bandwidth `b`), `p_c(u) = u^k` or `(ξu)^k` for the
  `k`-th entry of `R_{i,1}` / `R_{i,2}` and `1` for a `Z` entry, `ζ_c = Z_{i,j}` for a `Z` entry and
  `1` otherwise, `ε_c ∈ {ε_{i,y}, ε_{i,w_j}}`; at `q = 1` this is entry for entry the matrix printed on
  pp. 70-71. -/

/-! ## Convergence notions -/

/-- `X_n →p c` (outer probabilities). -/
def ConvInProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) : Prop :=
  ∀ δ > 0, Tendsto (fun n => P {ω | δ ≤ |X n ω - c|}) atTop (𝓝 0)

/-- Coordinatewise convergence in probability of finite vectors (equivalent to convergence in any
norm). -/
def ConvInProbVec {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ι → ℝ)
    (c : ι → ℝ) : Prop :=
  ∀ i, ConvInProb P (fun n ω => X n ω i) (c i)

/-- Entrywise convergence in probability of finite matrices. -/
def ConvInProbMat {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Matrix ι κ ℝ) (c : Matrix ι κ ℝ) : Prop :=
  ∀ i j, ConvInProb P (fun n ω => X n ω i j) (c i j)

/-- `X_n →d N(0, V)`: `V ≥ 0` and the distribution functions converge at every continuity point
of the `N(0, V)` distribution function. -/
def ConvInDistNormal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (V : ℝ) : Prop :=
  0 ≤ V ∧ ∀ x : ℝ, (0 < V ∨ x ≠ 0) →
    Tendsto (fun n => (P {ω | X n ω ≤ x}).toReal) atTop
      (𝓝 (cdf (gaussianReal 0 V.toNNReal) x))

/-! ## The observable design and sampling -/

/-- The law of the observables: a Lebesgue density `fD` of `D` and the conditional law `obs d` of
`(Y, W, Z, A)` given `D = d`, for every `d`. -/
structure Design (q : ℕ) where
  dstar : ℝ
  fD : ℝ → ℝ
  obs : Kernel ℝ (ℝ × Vec q × Vec q × ℝ)
  [obs_markov : IsMarkovKernel obs]
  fD_measurable : Measurable fD
  fD_nonneg : ∀ d, 0 ≤ fD d
  fD_total : ∫⁻ d, ENNReal.ofReal (fD d) = 1

attribute [instance] Design.obs_markov

/-- The two sides' one-sided filters at `0`. -/
def sideFilter : Side → Filter ℝ
  | Side.plus => 𝓝[>] 0
  | Side.minus => 𝓝[<] 0

/-- One-sided limit at `0` (Lean's `limUnder`; existence is asserted separately). -/
noncomputable def sideLim (s : Side) (f : ℝ → ℝ) : ℝ := limUnder (sideFilter s) f

/-- The one-sided limit at `0` exists. -/
def HasSideLim (s : Side) (f : ℝ → ℝ) : Prop := ∃ L, Tendsto f (sideFilter s) (𝓝 L)

/-- The half-line of the side: `(0, ∞)` or `(−∞, 0)`. -/
def halfLine : Side → Set ℝ
  | Side.plus => Ioi 0
  | Side.minus => Iio 0

/-- `f` is bounded on `S`. -/
def BddOn (f : ℝ → ℝ) (S : Set ℝ) : Prop := ∃ C, ∀ t ∈ S, |f t| ≤ C

/-- `f` is bounded away from `0` on `S`. -/
def AwayFromZero (f : ℝ → ℝ) (S : Set ℝ) : Prop := ∃ c > 0, ∀ t ∈ S, c ≤ f t

/-- The side's interval `(0, ε)` or `(−ε, 0)` of `d − d*`. -/
def sideInt (s : Side) (ε : ℝ) : Set ℝ :=
  match s with
  | Side.plus => Ioo 0 ε
  | Side.minus => Ioo (-ε) 0

namespace Design

variable {q : ℕ} (O : Design q)

/-- The law of `D`. -/
noncomputable def lawD : Measure ℝ := volume.withDensity fun d => ENNReal.ofReal (O.fD d)

/-- The joint law of an observation `(D, (Y, W, Z, A))`. -/
noncomputable def law : Measure (Obs q) := O.lawD ⊗ₘ O.obs

/-- `E[f(Y, W, Z, A) | D = d]`. -/
noncomputable def condE (f : ℝ × Vec q × Vec q × ℝ → ℝ) (d : ℝ) : ℝ := ∫ y, f y ∂(O.obs d)

/-- `μ_y(t) = E[Y | D = d* + t]`. -/
noncomputable def muY (t : ℝ) : ℝ := O.condE (fun y => y.1) (O.dstar + t)
/-- `μ_{w_j}(t) = E[W_j | D = d* + t]`. -/
noncomputable def muW (j : Fin q) (t : ℝ) : ℝ := O.condE (fun y => y.2.1 j) (O.dstar + t)
/-- `μ_{z_j}(t) = E[Z_j | D = d* + t]`. -/
noncomputable def muZ (j : Fin q) (t : ℝ) : ℝ := O.condE (fun y => y.2.2.1 j) (O.dstar + t)
/-- `μ_{z_j w_k}(t) = E[W_k Z_j | D = d* + t]`. -/
noncomputable def muZW (j k : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => y.2.2.1 j * y.2.1 k) (O.dstar + t)
/-- `E[Z_j Y | D = d* + t]`. -/
noncomputable def muZY (j : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => y.2.2.1 j * y.1) (O.dstar + t)

/-- `ε_y = Y − g(t) − Wᵀγ` at `d − d* = t`. -/
def epsY (g : ℝ → ℝ) (γ : Vec q) (t : ℝ) (y : ℝ × Vec q × Vec q × ℝ) : ℝ :=
  y.1 - g t - y.2.1 ⬝ᵥ γ
/-- `ε_{w_j} = W_j − μ_{w_j}(t)`. -/
noncomputable def epsW (j : Fin q) (t : ℝ) (y : ℝ × Vec q × Vec q × ℝ) : ℝ :=
  y.2.1 j - O.muW j t

/-- `σ²_{±,y}(t) = E[(Y − g_±(t) − Wᵀγ_±)² | D = d* + t]` (p. 25). -/
noncomputable def sigma2Y (g : ℝ → ℝ) (γ : Vec q) (t : ℝ) : ℝ :=
  O.condE (fun y => epsY g γ t y ^ 2) (O.dstar + t)
/-- `σ²_{w_j}(t) = E[(W_j − μ_{w_j}(t))² | D = d* + t]`. -/
noncomputable def sigma2W (j : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => O.epsW j t y ^ 2) (O.dstar + t)
/-- `σ²_{z_j}(t) = E[(Z_j − μ_{z_j}(t))² | D = d* + t]`. -/
noncomputable def sigma2Z (j : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => (y.2.2.1 j - O.muZ j t) ^ 2) (O.dstar + t)
/-- `ρ_{y²z}(t)_k = E[ε_y² Z_k | D]` (p. 60). -/
noncomputable def rhoY2Z (g : ℝ → ℝ) (γ : Vec q) (k : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => epsY g γ t y ^ 2 * y.2.2.1 k) (O.dstar + t)
/-- `ρ_{y²zzᵀ}(t)_{kl} = E[ε_y² Z_k Z_l | D]`. -/
noncomputable def rhoY2ZZ (g : ℝ → ℝ) (γ : Vec q) (k l : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => epsY g γ t y ^ 2 * y.2.2.1 k * y.2.2.1 l) (O.dstar + t)
/-- `ρ_{y w_j z}(t)_k = E[ε_y ε_{w_j} Z_k | D]`. -/
noncomputable def rhoYWZ (g : ℝ → ℝ) (γ : Vec q) (j k : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => epsY g γ t y * O.epsW j t y * y.2.2.1 k) (O.dstar + t)
/-- `ρ_{y w_j}(t) = E[ε_y ε_{w_j} | D]`. -/
noncomputable def rhoYW (g : ℝ → ℝ) (γ : Vec q) (j : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => epsY g γ t y * O.epsW j t y) (O.dstar + t)
/-- `ρ_{z_k w_j}(t) = E[Z_k ε_{w_j} | D]`. -/
noncomputable def rhoZW (k j : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => y.2.2.1 k * O.epsW j t y) (O.dstar + t)
/-- `ρ_{w_j w_k}(t) = E[ε_{w_j} ε_{w_k} | D]`. -/
noncomputable def rhoWW (j k : Fin q) (t : ℝ) : ℝ :=
  O.condE (fun y => O.epsW j t y * O.epsW k t y) (O.dstar + t)

/-- The moment bound of Assumption 7d at `d`: the `(2+ζ)`-th absolute moment exists and is `< M`. -/
def MomentLt (f : ℝ × Vec q × Vec q × ℝ → ℝ) (ζ Mb d : ℝ) : Prop :=
  Integrable (fun y => |f y| ^ (2 + ζ)) (O.obs d) ∧ ∫ y, |f y| ^ (2 + ζ) ∂(O.obs d) < Mb

/-- The conditional laws of `f(Y, W, Z, A)` given `D = d`, `d ∈ S`, are uniformly integrable:
for every `η > 0` there is a level `Mb` beyond which the tail expectation
`E[|f| 1(|f| > Mb) | D = d]` is below `η` for every `d ∈ S`. -/
def UIOn (f : ℝ × Vec q × Vec q × ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ η > 0, ∃ Mb : ℝ, ∀ d ∈ S, ∫ y in {y | Mb < |f y|}, |f y| ∂(O.obs d) < η

/-- The summands of the local design matrices and moment vectors (`Y`, `W_j`, `Z_j`, `Z_jW_k`,
`Z_jY`) have uniformly integrable conditional laws given `D = d` on `D(ε)`.  This premise is a
correction (DISPROOF.md §7): Assumption 7 bounds the conditional means and the moments of the
residuals but never the tails of `Z_j` or `Z_jW_k`, and without such a bound the averages
`n⁻¹ Σ ω_{i,±} Z_i W_iᵀ` need not converge in probability. -/
def DesignUI (ε : ℝ) : Prop :=
  O.UIOn (fun y => y.1) (Dnbhd O.dstar ε) ∧
  (∀ j, O.UIOn (fun y => y.2.1 j) (Dnbhd O.dstar ε)) ∧
  (∀ j, O.UIOn (fun y => y.2.2.1 j) (Dnbhd O.dstar ε)) ∧
  (∀ j k, O.UIOn (fun y => y.2.2.1 j * y.2.1 k) (Dnbhd O.dstar ε)) ∧
  ∀ j, O.UIOn (fun y => y.2.2.1 j * y.1) (Dnbhd O.dstar ε)

/-! ## Assumptions 7 and 8 (pp. 25-26) -/

/-- Assumption 7a (continuous mean). -/
def Assumption7a (ε : ℝ) (g : Side → ℝ → ℝ) : Prop :=
  (ContDiffOn ℝ 3 (g Side.plus) (Ioo 0 ε) ∧ BddOn (g Side.plus) (Ioo 0 ε)) ∧
  (∀ j, ContDiffOn ℝ 3 (O.muW j) (Ioo 0 ε) ∧ BddOn (O.muW j) (Ioo 0 ε)) ∧
  (∀ j, ContinuousOn (O.muZ j) (Ioo 0 ε) ∧ BddOn (O.muZ j) (Ioo 0 ε)) ∧
  (∀ j k, ContinuousOn (O.muZW j k) (Ioo 0 ε) ∧ BddOn (O.muZW j k) (Ioo 0 ε)) ∧
  (ContDiffOn ℝ 3 O.muY (Ioo (-ε) 0) ∧ BddOn O.muY (Ioo (-ε) 0)) ∧
  (∀ j, ContDiffOn ℝ 3 (O.muW j) (Ioo (-ε) 0) ∧ BddOn (O.muW j) (Ioo (-ε) 0)) ∧
  (∀ j, ContinuousOn (O.muZ j) (Ioo (-ε) 0) ∧ BddOn (O.muZ j) (Ioo (-ε) 0)) ∧
  (∀ j k, ContinuousOn (O.muZW j k) (Ioo (-ε) 0) ∧ BddOn (O.muZW j k) (Ioo (-ε) 0))

/-- Assumption 7b (continuous variance), on each side with that side's `g_±, γ_±`. -/
def Assumption7b (ε : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q) : Prop :=
  ∀ s : Side,
    (ContinuousOn (O.sigma2Y (g s) (γ s)) (sideInt s ε) ∧
      AwayFromZero (O.sigma2Y (g s) (γ s)) (sideInt s ε)) ∧
    (∀ j, ContinuousOn (O.sigma2W j) (sideInt s ε) ∧ AwayFromZero (O.sigma2W j) (sideInt s ε)) ∧
    (∀ j, ContinuousOn (O.sigma2Z j) (sideInt s ε) ∧ AwayFromZero (O.sigma2Z j) (sideInt s ε)) ∧
    (∀ k, ContinuousOn (O.rhoY2Z (g s) (γ s) k) (sideInt s ε)) ∧
    (∀ k l, ContinuousOn (O.rhoY2ZZ (g s) (γ s) k l) (sideInt s ε)) ∧
    (∀ j k, ContinuousOn (O.rhoYWZ (g s) (γ s) j k) (sideInt s ε)) ∧
    (∀ j, ContinuousOn (O.rhoYW (g s) (γ s) j) (sideInt s ε)) ∧
    (∀ k j, ContinuousOn (O.rhoZW k j) (sideInt s ε)) ∧
    (∀ j k, ContinuousOn (O.rhoWW j k) (sideInt s ε))

/-- Assumption 7c (continuous distribution): `f_d` is bounded, continuous and nonzero on `D(ε)`. -/
def Assumption7c (ε : ℝ) : Prop :=
  BddOn O.fD (Dnbhd O.dstar ε) ∧ ContinuousOn O.fD (Dnbhd O.dstar ε) ∧
    ∀ d ∈ Dnbhd O.dstar ε, O.fD d ≠ 0

/-- Assumption 7d (bounded higher moments), each side with its own `g_±, γ_±`: for some `ζ > 0`
and `M`, the conditional `(2+ζ)`-th absolute moments of `ε_y`, `ε_{w_j}` and `Z_j ε_y` are `< M`. -/
def Assumption7d (ε : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q) : Prop :=
  ∃ ζ > 0, ∃ Mb : ℝ, ∀ s : Side, ∀ t ∈ sideInt s ε, ∀ j : Fin q,
    O.MomentLt (epsY (g s) (γ s) t) ζ Mb (O.dstar + t) ∧
    O.MomentLt (O.epsW j t) ζ Mb (O.dstar + t) ∧
    O.MomentLt (fun y => y.2.2.1 j * epsY (g s) (γ s) t y) ζ Mb (O.dstar + t)

/-- Assumption 7 (a-d). -/
def Assumption7 (ε : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q) : Prop :=
  O.Assumption7a ε g ∧ O.Assumption7b ε g γ ∧ O.Assumption7c ε ∧ O.Assumption7d ε g γ

end Design

/-- Assumption 8 (kernel, p. 26): `K ≥ 0`, symmetric, bounded, continuous at `0`, with bounded
support (and measurable, so that the kernel constants are integrals). -/
def Assumption8 (K : ℝ → ℝ) : Prop :=
  (∀ u, 0 ≤ K u) ∧ (∀ u, K (-u) = K u) ∧ (∃ C, ∀ u, K u ≤ C) ∧ ContinuousAt K 0 ∧
    (∃ R, ∀ u, R < |u| → K u = 0) ∧ Measurable K

/-- The kernel constants `γ_{k,j} = ∫_0^∞ u^k K(u)^j du` (right) and their left analogues
`∫_{-∞}^0 u^k K(u)^j du` (p. 58). -/
noncomputable def kgam (K : ℝ → ℝ) (s : Side) (k j : ℕ) : ℝ := ∫ u in halfLine s, u ^ k * K u ^ j

/-- `γ̄_{k,2}(ξ) = ∫_0^∞ u^k K(u) K(ξu) du` (and its left analogue). -/
noncomputable def kgamBar (K : ℝ → ℝ) (s : Side) (k : ℕ) (ξ : ℝ) : ℝ :=
  ∫ u in halfLine s, u ^ k * K u * K (ξ * u)

/-- The MSE-optimal bandwidth sequence `c n^{−1/5}`. -/
noncomputable def bwSeq (c : ℝ) (n : ℕ) : ℝ := c * (n : ℝ) ^ (-(1 / 5 : ℝ))

/-- `g_±^{(m)}(0)`: one-sided limit at `0` of the `m`-th derivative. -/
noncomputable def gDer (s : Side) (g : ℝ → ℝ) (m : ℕ) : ℝ := sideLim s (iteratedDeriv m g)

/-- `C = c_h^{5/2}` (p. 58). -/
noncomputable def constC (ch : ℝ) : ℝ := ch ^ (5 / 2 : ℝ)

namespace Design

variable {q : ℕ} (O : Design q)

/-! ## One-sided limits at the cutoff and the population objects -/

/-- `f_{d,±}(d*) = lim_{ε↓0} f_d(d* ± ε)`. -/
noncomputable def fSide (s : Side) : ℝ := sideLim s fun t => O.fD (O.dstar + t)
/-- `μ_{±,w}(0)`. -/
noncomputable def muW0 (s : Side) : Vec q := fun j => sideLim s (O.muW j)
/-- `μ_{±,z}(0)`. -/
noncomputable def muZ0 (s : Side) : Vec q := fun j => sideLim s (O.muZ j)
/-- `μ_{±,zwᵀ}(0)`. -/
noncomputable def muZW0 (s : Side) : Matrix (Fin q) (Fin q) ℝ := fun j k => sideLim s (O.muZW j k)
/-- `μ^{(m)}_{±,w_j}(0)`. -/
noncomputable def muWDer (s : Side) (j : Fin q) (m : ℕ) : ℝ := sideLim s (iteratedDeriv m (O.muW j))

/-- The one-sided limits of the means used in Section 5 and Appendix E exist on both sides:
`f_{d,±}(d*)`, `E[Y|D]`, `E[W_j|D]`, `E[Z_j|D]`, `E[Z_jW_k|D]`, `E[Z_jY|D]`. -/
def MeanLimits : Prop :=
  ∀ s : Side, HasSideLim s (fun t => O.fD (O.dstar + t)) ∧ HasSideLim s O.muY ∧
    (∀ j, HasSideLim s (O.muW j)) ∧ (∀ j, HasSideLim s (O.muZ j)) ∧
    (∀ j k, HasSideLim s (O.muZW j k)) ∧ ∀ j, HasSideLim s (O.muZY j)

/-- The conditional means used by Section 5 exist near the cutoff: `Y`, `W_j`, `Z_j`, `Z_jW_k`
and `Z_jY` are integrable given `D = d` for every `d ∈ D(ε)` (the paper's `E[· | D = d]`). -/
def MeansIntegrable (ε : ℝ) : Prop :=
  ∀ d ∈ Dnbhd O.dstar ε, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.1) (O.obs d) ∧
    (∀ j, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.1 j) (O.obs d)) ∧
    (∀ j, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.2.1 j) (O.obs d)) ∧
    (∀ j k, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.2.1 j * y.2.1 k) (O.obs d)) ∧
    ∀ j, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.2.1 j * y.1) (O.obs d)

/-- `Γ_{±,1} = f_{d,±}(d*) [[γ₀₁, γ₁₁], [γ₁₁, γ₂₁]]` (Lemma F.2). -/
noncomputable def Gamma1 (K : ℝ → ℝ) (s : Side) : Matrix (Fin 2) (Fin 2) ℝ :=
  O.fSide s • Matrix.of fun a b => kgam K s (a.val + b.val) 1

/-- `Γ_{±,2} = f_{d,±}(d*) [γ_{a+b,1}]_{a,b ≤ 2}` (Lemma F.7). -/
noncomputable def Gamma2 (K : ℝ → ℝ) (s : Side) : Matrix (Fin 3) (Fin 3) ℝ :=
  O.fSide s • Matrix.of fun a b => kgam K s (a.val + b.val) 1

/-- `Ψ_{±,1}` (Lemma F.1): `f_{d,±}(d*)` times the block matrix
`[[Γ-block, (γ₀₁, γ₁₁)ᵀ μ_wᵀ], [μ_z (γ₀₁, γ₁₁), γ₀₁ μ_{zwᵀ}]]`. -/
noncomputable def Psi1 (K : ℝ → ℝ) (s : Side) : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) ℝ :=
  O.fSide s • Matrix.fromBlocks (Matrix.of fun a b => kgam K s (a.val + b.val) 1)
    (vecMulVec (fun a : Fin 2 => kgam K s a.val 1) (O.muW0 s))
    (vecMulVec (O.muZ0 s) (fun a : Fin 2 => kgam K s a.val 1))
    (kgam K s 0 1 • O.muZW0 s)

/-- `Ψ_{±,2}` (Lemma F.8), the same block form with `(γ₀₁, γ₁₁, γ₂₁)`. -/
noncomputable def Psi2 (K : ℝ → ℝ) (s : Side) : Matrix (Fin 3 ⊕ Fin q) (Fin 3 ⊕ Fin q) ℝ :=
  O.fSide s • Matrix.fromBlocks (Matrix.of fun a b => kgam K s (a.val + b.val) 1)
    (vecMulVec (fun a : Fin 3 => kgam K s a.val 1) (O.muW0 s))
    (vecMulVec (O.muZ0 s) (fun a : Fin 3 => kgam K s a.val 1))
    (kgam K s 0 1 • O.muZW0 s)

/-- `Ω_± = f_{d,±}(d*) (γ₂₁, γ₃₁, γ₂₁ μ_{±,z}(0)ᵀ)ᵀ` (Lemma F.6). -/
noncomputable def Omega (K : ℝ → ℝ) (s : Side) : Fin 2 ⊕ Fin q → ℝ :=
  O.fSide s • Sum.elim ![kgam K s 2 1, kgam K s 3 1] (kgam K s 2 1 • O.muZ0 s)

/-- `Λ_± = f_{d,±}(d*) (γ₂₁, γ₃₁)ᵀ` (Lemma F.5). -/
noncomputable def Lambda (K : ℝ → ℝ) (s : Side) : Fin 2 → ℝ :=
  O.fSide s • ![kgam K s 2 1, kgam K s 3 1]

/-- `η_{±,IV} = (C/2) g_±^{(2)}(0) Ω_±` (Lemma F.3). -/
noncomputable def etaIV (K : ℝ → ℝ) (ch : ℝ) (s : Side) (g : ℝ → ℝ) : Fin 2 ⊕ Fin q → ℝ :=
  (constC ch / 2 * gDer s g 2) • O.Omega K s

/-- `η_{±,w_j} = (C/2) Λ_± μ^{(2)}_{±,w_j}(0)` (Lemma F.4). -/
noncomputable def etaW (K : ℝ → ℝ) (ch : ℝ) (s : Side) (j : Fin q) : Fin 2 → ℝ :=
  (constC ch / 2 * O.muWDer s j 2) • O.Lambda K s

/-- `e_{+,w} = (1, 0, β^w_{+,0}ᵀ)ᵀ` with `β^w_{+,0} = μ_{+,w}(0)`. -/
noncomputable def eW : Fin 2 ⊕ Fin q → ℝ := Sum.elim ![1, 0] (O.muW0 Side.plus)

/-- `ν_+ = (g_+(0), h g_+'(0), γ_+ᵀ)ᵀ` at bandwidth `h` (p. 59). -/
noncomputable def nuPlus (h : ℝ) (g : ℝ → ℝ) (γ : Vec q) : Fin 2 ⊕ Fin q → ℝ :=
  Sum.elim ![gDer Side.plus g 0, h * gDer Side.plus g 1] γ

/-- `τ_pdd = g_+(0) + β^{w ᵀ}_{+,0}γ_+ − (g_−(0) + β^{w ᵀ}_{+,0}γ_−)` (p. 22). -/
noncomputable def tauPdd (g : Side → ℝ → ℝ) (γ : Side → Vec q) : ℝ :=
  gDer Side.plus (g Side.plus) 0 + O.muW0 Side.plus ⬝ᵥ γ Side.plus -
    (gDer Side.minus (g Side.minus) 0 + O.muW0 Side.plus ⬝ᵥ γ Side.minus)

/-- `τ^y_rdd = lim E[Y | D = d* + ε] − lim E[Y | D = d* − ε]`. -/
noncomputable def tauYRdd : ℝ := sideLim Side.plus O.muY - sideLim Side.minus O.muY

/-- `τ^w_rdd ∈ ℝ^q`. -/
noncomputable def tauWRdd : Vec q := O.muW0 Side.plus - O.muW0 Side.minus

/-- `lim_{ε↓0} Cov(Z, Wᵀ | D = d* ± ε)`. -/
noncomputable def covZW (s : Side) : Matrix (Fin q) (Fin q) ℝ :=
  fun j k => sideLim s fun t => O.muZW j k t - O.muZ j t * O.muW k t

/-- `lim_{ε↓0} Cov(Z, Y | D = d* ± ε)`. -/
noncomputable def covZY (s : Side) : Vec q :=
  fun j => sideLim s fun t => O.muZY j t - O.muZ j t * O.muY t

/-- `γ_− = lim Cov(Z, Wᵀ | D = d* − ε)⁻¹ Cov(Z, Y | D = d* − ε)` (Proposition 2). -/
noncomputable def gammaMinusLim : Vec q := (O.covZW Side.minus)⁻¹ *ᵥ O.covZY Side.minus

/-! ## Scores (p. 65) and the variance (Lemma F.11, Theorem 2) -/

end Design

/-- Coordinates of `X_{i,+}`: the IV block `(R_{i,1}; Z_i)ε_y` (bandwidth `h`), the IV block
`(R_{i,2}; Z_i)ε_y` (bandwidth `b`), the blocks `R_{i,1}ε_{w_j}` (`h`) and `R_{i,2}ε_{w_j}` (`b`),
`j = 1, …, q`, in the order of p. 65. -/
abbrev XIdxP (q : ℕ) := (Fin 2 ⊕ Fin q) ⊕ (Fin 3 ⊕ Fin q) ⊕ (Fin q × Fin 2) ⊕ (Fin q × Fin 3)

/-- Coordinates of `X_{i,−}`: the two IV blocks. -/
abbrev XIdxM (q : ℕ) := (Fin 2 ⊕ Fin q) ⊕ (Fin 3 ⊕ Fin q)

/-- The description of one score coordinate: localized at `b` (else `h`), the power of the
localized running variable, the `Z` entry (if any), the residual (`none` = `ε_y`, `some j` =
`ε_{w_j}`). -/
structure Coord (q : ℕ) where
  isB : Bool
  pow : ℕ
  zIdx : Option (Fin q)
  wRes : Option (Fin q)

/-- The coordinates of `X_{i,+}`. -/
def coordP {q : ℕ} : XIdxP q → Coord q
  | Sum.inl (Sum.inl k) => ⟨false, k.val, none, none⟩
  | Sum.inl (Sum.inr j) => ⟨false, 0, some j, none⟩
  | Sum.inr (Sum.inl (Sum.inl k)) => ⟨true, k.val, none, none⟩
  | Sum.inr (Sum.inl (Sum.inr j)) => ⟨true, 0, some j, none⟩
  | Sum.inr (Sum.inr (Sum.inl jk)) => ⟨false, jk.2.val, none, some jk.1⟩
  | Sum.inr (Sum.inr (Sum.inr jk)) => ⟨true, jk.2.val, none, some jk.1⟩

/-- The coordinates of `X_{i,−}`. -/
def coordM {q : ℕ} : XIdxM q → Coord q
  | Sum.inl (Sum.inl k) => ⟨false, k.val, none, none⟩
  | Sum.inl (Sum.inr j) => ⟨false, 0, some j, none⟩
  | Sum.inr (Sum.inl k) => ⟨true, k.val, none, none⟩
  | Sum.inr (Sum.inr j) => ⟨true, 0, some j, none⟩

namespace Tuning

variable {q : ℕ} (T : Tuning)

/-- One score coordinate of an observation, with residual functions `ry` (for `ε_y`) and `rw j`
(for `ε_{w_j}`): `1(side) K((D − d*)/bw) ((D − d*)/bw)^k · Z_j · ε` (p. 65). -/
noncomputable def scoreCoord (s : Side) (c : Coord q) (ry : Obs q → ℝ) (rw : Fin q → Obs q → ℝ)
    (o : Obs q) : ℝ :=
  let bw := if c.isB then T.b else T.h
  T.sideInd s o.D * T.K ((o.D - T.dstar) / bw) * ((o.D - T.dstar) / bw) ^ c.pow *
    (match c.zIdx with | none => 1 | some j => o.Z j) *
    (match c.wRes with | none => ry o | some j => rw j o)

end Tuning

namespace Design

variable {q : ℕ} (O : Design q)

/-- The true residual `ε_{i,y} = Y_i − g(D_i − d*) − W_iᵀγ`. -/
def residY (g : ℝ → ℝ) (γ : Vec q) (o : Obs q) : ℝ := o.Y - g (o.D - O.dstar) - o.W ⬝ᵥ γ

/-- The true residual `ε_{i,w_j} = W_{i,j} − μ_{w_j}(D_i − d*)`. -/
noncomputable def residW (j : Fin q) (o : Obs q) : ℝ := o.W j - O.muW j (o.D - O.dstar)

/-- `X_{i,+}` (p. 65) at tuning `T`. -/
noncomputable def XP (T : Tuning) (g : Side → ℝ → ℝ) (γ : Side → Vec q) (o : Obs q) :
    XIdxP q → ℝ :=
  fun c => T.scoreCoord Side.plus (coordP c) (O.residY (g Side.plus) (γ Side.plus)) O.residW o

/-- `X_{i,−}` (p. 65) at tuning `T`. -/
noncomputable def XM (T : Tuning) (g : Side → ℝ → ℝ) (γ : Side → Vec q) (o : Obs q) :
    XIdxM q → ℝ :=
  fun c => T.scoreCoord Side.minus (coordM c) (O.residY (g Side.minus) (γ Side.minus)) O.residW o

/-- The limit of the conditional moment `E[ε_c ε_{c'} ζ_c ζ_{c'} | D = d* + t]` for two score
coordinates (`σ²_{±,y}`, `ρ_{±,y²z}`, `ρ_{±,y²zzᵀ}`, `ρ_{±,yw_j}`, `ρ_{±,yw_jz}`, `σ²_{±,w_j}`,
`ρ_{±,w_jw_k}` at `0`, p. 60). -/
noncomputable def coordMoment (g : ℝ → ℝ) (γ : Vec q) (c c' : Coord q) (t : ℝ) : ℝ :=
  O.condE (fun y =>
    (match c.wRes with | none => epsY g γ t y | some j => O.epsW j t y) *
    (match c'.wRes with | none => epsY g γ t y | some j => O.epsW j t y) *
    (match c.zIdx with | none => 1 | some j => y.2.2.1 j) *
    (match c'.zIdx with | none => 1 | some j => y.2.2.1 j)) (O.dstar + t)

end Design

/-- The localized kernel–polynomial factor `K_c(u) p_c(u)` of a coordinate (`u = (D − d*)/h`,
`(D − d*)/b = ξu`). -/
noncomputable def coordKernel (K : ℝ → ℝ) (ξ : ℝ) {q : ℕ} (c : Coord q) (u : ℝ) : ℝ :=
  if c.isB then K (ξ * u) * (ξ * u) ^ c.pow else K u * u ^ c.pow

namespace Design

variable {q : ℕ} (O : Design q)

/-- `Σ_{x,±}` of Lemma F.11, entrywise (see the module note). -/
noncomputable def SigmaX {ι : Type*} (coord : ι → Coord q) (K : ℝ → ℝ) (ξ : ℝ) (s : Side)
    (g : ℝ → ℝ) (γ : Vec q) : Matrix ι ι ℝ :=
  fun c c' => O.fSide s * (∫ u in halfLine s, coordKernel K ξ (coord c) u *
      coordKernel K ξ (coord c') u) * sideLim s (O.coordMoment g γ (coord c) (coord c'))

/-- `Σ_{x,+}`. -/
noncomputable def SigmaXP (K : ℝ → ℝ) (ξ : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q) :
    Matrix (XIdxP q) (XIdxP q) ℝ :=
  O.SigmaX coordP K ξ Side.plus (g Side.plus) (γ Side.plus)

/-- `Σ_{x,−}`. -/
noncomputable def SigmaXM (K : ℝ → ℝ) (ξ : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q) :
    Matrix (XIdxM q) (XIdxM q) ℝ :=
  O.SigmaX coordM K ξ Side.minus (g Side.minus) (γ Side.minus)

/-- The one-sided limits used by the bias and variance formulas exist: `g_±^{(m)}(0)` and
`μ^{(m)}_{±,w_j}(0)` for `m ≤ 2`, and the residual moment limits entering `Σ_{x,+}` (pairs of
coordinates of `X_{i,+}`) and `Σ_{x,−}` (pairs of coordinates of `X_{i,−}`). -/
def BiasLimits (g : Side → ℝ → ℝ) (γ : Side → Vec q) : Prop :=
  (∀ s : Side, (∀ m ≤ 2, HasSideLim s (iteratedDeriv m (g s))) ∧
    ∀ j, ∀ m ≤ 2, HasSideLim s (iteratedDeriv m (O.muW j))) ∧
  (∀ c c' : XIdxP q, HasSideLim Side.plus
      (O.coordMoment (g Side.plus) (γ Side.plus) (coordP c) (coordP c'))) ∧
  ∀ c c' : XIdxM q, HasSideLim Side.minus
      (O.coordMoment (g Side.minus) (γ Side.minus) (coordM c) (coordM c'))

/-- The population score `s_+` (p. 69). -/
noncomputable def sP (K : ℝ → ℝ) (ξ : ℝ) (γ : Side → Vec q) : XIdxP q → ℝ
  | Sum.inl i => (O.eW ᵥ* (O.Psi1 K Side.plus)⁻¹) i
  | Sum.inr (Sum.inl i) => -(ξ ^ 3 * (O.eW ⬝ᵥ ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.Omega K Side.plus)) *
      (O.Psi2 K Side.plus)⁻¹ (Sum.inl 2) i)
  | Sum.inr (Sum.inr (Sum.inl jk)) => (γ Side.plus jk.1 - γ Side.minus jk.1) *
      (O.Gamma1 K Side.plus)⁻¹ 0 jk.2
  | Sum.inr (Sum.inr (Sum.inr jk)) => -(ξ ^ 3 * (γ Side.plus jk.1 - γ Side.minus jk.1) *
      ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.Lambda K Side.plus) 0 * (O.Gamma2 K Side.plus)⁻¹ 2 jk.2)

/-- The population score `s_−`: the probability limit of `ŝ_−` (p. 65), whose first block is
`−(e_{+,w}ᵀΨ_{−,1}⁻¹)ᵀ`. -/
noncomputable def sM (K : ℝ → ℝ) (ξ : ℝ) : XIdxM q → ℝ
  | Sum.inl i => -(O.eW ᵥ* (O.Psi1 K Side.minus)⁻¹) i
  | Sum.inr i => ξ ^ 3 * (O.eW ⬝ᵥ ((O.Psi1 K Side.minus)⁻¹ *ᵥ O.Omega K Side.minus)) *
      (O.Psi2 K Side.minus)⁻¹ (Sum.inl 2) i

/-- `V = s_+ᵀΣ_{x,+}s_+ + s_−ᵀΣ_{x,−}s_−` with `ξ = c_h/c_b`. -/
noncomputable def Vvar (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q) : ℝ :=
  O.sP K (ch / cb) γ ⬝ᵥ (O.SigmaXP K (ch / cb) g γ *ᵥ O.sP K (ch / cb) γ) +
    O.sM K (ch / cb) ⬝ᵥ (O.SigmaXM K (ch / cb) g γ *ᵥ O.sM K (ch / cb))

end Design

namespace Tuning

variable {q : ℕ} (T : Tuning)

/-- The estimated score `ŝ_+` (p. 65), with `ξ = h/b`; the third block carries the true
`γ_{+,j} − γ_{−,j}`, as printed. -/
noncomputable def sHatP (γ : Side → Vec q) (x : ℕ → Obs q) (n : ℕ) : XIdxP q → ℝ
  | Sum.inl i => (T.eHatW x n ᵥ* (T.PsiHat1 Side.plus x n)⁻¹) i
  | Sum.inr (Sum.inl i) => -((T.h / T.b) ^ 3 *
      (T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.plus x n)⁻¹ *ᵥ T.OmegaHat Side.plus x n)) *
      (T.PsiHat2 Side.plus x n)⁻¹ (Sum.inl 2) i)
  | Sum.inr (Sum.inr (Sum.inl jk)) => (γ Side.plus jk.1 - γ Side.minus jk.1) *
      (T.GammaHat1 Side.plus x n)⁻¹ 0 jk.2
  | Sum.inr (Sum.inr (Sum.inr jk)) => -((T.h / T.b) ^ 3 *
      (T.gammaHat Side.plus x n jk.1 - T.gammaHat Side.minus x n jk.1) *
      ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ T.LambdaHat Side.plus x n) 0 *
      (T.GammaHat2 Side.plus x n)⁻¹ 2 jk.2)

/-- The estimated score `ŝ_−` (p. 65). -/
noncomputable def sHatM (x : ℕ → Obs q) (n : ℕ) : XIdxM q → ℝ
  | Sum.inl i => -(T.eHatW x n ᵥ* (T.PsiHat1 Side.minus x n)⁻¹) i
  | Sum.inr i => (T.h / T.b) ^ 3 *
      (T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.minus x n)⁻¹ *ᵥ T.OmegaHat Side.minus x n)) *
      (T.PsiHat2 Side.minus x n)⁻¹ (Sum.inl 2) i

/-- Estimated residuals of `X̃_{i,±}` (p. 69): `ε̂_y = Y − R_{i,2}ᵀπ̂_± − W_iᵀγ̂_±`. -/
noncomputable def residYHat (s : Side) (x : ℕ → Obs q) (n : ℕ) (o : Obs q) : ℝ :=
  o.Y - T.R2 o ⬝ᵥ T.piHat s x n - o.W ⬝ᵥ T.gammaHat s x n

/-- `ε̂_{w_j} = W_j − R_{i,2}ᵀκ̂^{w_j}_+`. -/
noncomputable def residWHat (x : ℕ → Obs q) (n : ℕ) (j : Fin q) (o : Obs q) : ℝ :=
  o.W j - T.R2 o ⬝ᵥ T.kappaHat Side.plus x n j

/-- `(n h)⁻¹ Σ_{i<n} X̃_{i,±} X̃_{i,±}ᵀ`. -/
noncomputable def SigmaHat {ι : Type*} (coord : ι → Coord q) (s : Side) (x : ℕ → Obs q) (n : ℕ) :
    Matrix ι ι ℝ :=
  fun c c' => ((n : ℝ) * T.h)⁻¹ * ∑ i ∈ Finset.range n,
    T.scoreCoord s (coord c) (T.residYHat s x n) (T.residWHat x n) (x i) *
      T.scoreCoord s (coord c') (T.residYHat s x n) (T.residWHat x n) (x i)

/-- `V̂ = ŝ_+ᵀ((nh)⁻¹ΣX̃_{i,+}X̃_{i,+}ᵀ)ŝ_+ + ŝ_−ᵀ((nh)⁻¹ΣX̃_{i,−}X̃_{i,−}ᵀ)ŝ_−` (p. 69). -/
noncomputable def VHat (γ : Side → Vec q) (x : ℕ → Obs q) (n : ℕ) : ℝ :=
  T.sHatP γ x n ⬝ᵥ (T.SigmaHat coordP Side.plus x n *ᵥ T.sHatP γ x n) +
    T.sHatM x n ⬝ᵥ (T.SigmaHat coordM Side.minus x n *ᵥ T.sHatM x n)

end Tuning

/-- The i.i.d. sampling reading: `X i`, `i ∈ ℕ`, are independent measurable copies of an
observation with law `O.law`. -/
def IsIIDSample {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (O : Design q) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ (∀ i, P.map (X i) = O.law) ∧
    iIndepFun X P

/-- The sample path `ω ↦ (X i ω)_i`. -/
def path {Ω : Type*} {q : ℕ} (X : ℕ → Ω → Obs q) (ω : Ω) : ℕ → Obs q := fun i => X i ω

/-- The tuning at sample size `n`: `h_n = c_h n^{−1/5}`, `b_n = c_b n^{−1/5}`. -/
noncomputable def tuningAt (K : ℝ → ℝ) (dstar ch cb : ℝ) (n : ℕ) : Tuning :=
  ⟨K, dstar, bwSeq ch n, bwSeq cb n⟩

/-- The design `O` is the observable law of the structural model `M`: the same cutoff and, for
every `d`, the law of `(Y, W, Z, A)` given `D = d`. -/
def Generates {q : ℕ} {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy]
    [MeasurableSpace Hw] [MeasurableSpace Ha] (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha)
    (O : Design q) : Prop :=
  O.dstar = M.dstar ∧ ∀ d, O.obs d = (M.lawD d).map fun p =>
    (M.Yof d p.2.1 p.1 p.2.2, M.Wof d p.2.1 p.1 p.2.2, p.2.1, M.Aof d p.2.1 p.1 p.2.2)

/-- Equation (1) holds almost surely: the bridges are partially linear,
`h_±(d − d*, W) = g_±(d − d*) + Wᵀγ_±` almost surely given `D = d`, for `d ∈ D_±(ε)`. -/
def Eq1AS {q : ℕ} {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy]
    [MeasurableSpace Hw] [MeasurableSpace Ha] (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (ε : ℝ)
    (hp hm : ℝ → Vec q → ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q) : Prop :=
  (∀ d ∈ Dplus M.dstar ε, ∀ᵐ w ∂(M.lawW_D d),
      hp (d - M.dstar) w = g Side.plus (d - M.dstar) + w ⬝ᵥ γ Side.plus) ∧
  ∀ d ∈ Dminus M.dstar ε, ∀ᵐ w ∂(M.lawW_D d),
      hm (d - M.dstar) w = g Side.minus (d - M.dstar) + w ⬝ᵥ γ Side.minus

/-- "The conditions of Theorem 2" (pp. 29, 58): Assumptions 1, 2, 3, 4, 5 for the structural model
`M` with bridges satisfying equation (1) almost surely, Assumptions 7 and 8 for its observable
design `O`, MSE-optimal bandwidths `h_n = c_h n^{−1/5}`, `b_n = c_b n^{−1/5}` (`c_h, c_b > 0`), an
i.i.d. sample, and the existence of the conditional means and of the one-sided limits of
pp. 59-60 that the statements use. -/
structure Thm2Conditions {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q) :
    Prop where
  eps_pos : 0 < ε
  support : M.IsPlaceboSupport ε Zε
  a1 : M.Assumption1
  a2 : M.Assumption2 ε Zε
  a3 : M.Assumption3 ε
  a4 : M.Assumption4 ε
  a5 : ∃ hp hm, M.IsBridgePlus ε hp ∧ M.IsBridgeMinus ε hm ∧ Eq1AS M ε hp hm g γ
  a7 : O.Assumption7 ε g γ
  a8 : Assumption8 K
  gen : Generates M O
  ch_pos : 0 < ch
  cb_pos : 0 < cb
  sample : IsIIDSample P X O
  meansIntegrable : O.MeansIntegrable ε
  meanLimits : O.MeanLimits
  biasLimits : O.BiasLimits g γ

end PlaceboDiscontinuity


