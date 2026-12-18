-- Prove2me | Definitions.hex_3a.hex_1f.Def_DynThreshRD_Regularity
-- name    : DynThreshRD_Regularity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:41.54248+00:00
-- url     : https://prove2.me/theorems/3a1fd340-11f4-54ba-82c4-cd840f804b0f
-- title:
--   Assumptions 5-6 and the bias and variance constants (12)-(14) of Theorem 5
-- statement:
--   Conditional second moments m^R_{2,t}(s, z, a) and cross-moments of the full discounted future sums Γ^R_t given (S_t, Z_t, A_t); Assumption 5 (kernel K continuous, nonnegative, supported on [-1,1] and not identically zero on [0,1]; continuity of m^R_{2,t} at c; local envelopes B_{f,t}, B_{m2,t} with E[∑_t γ^t B_{m2,t} B_{f,t}] < ∞; sup_t E[Y_t^2] < ∞); Assumption 6 (second derivatives of f_t, Q^Y, Q^A on [c-η, c+η] with integrable envelopes, cross-time summability, continuity of the cross-moments); the constants κ_j, ρ_j, ξ_1, ξ_2, F(z), μ_{R,a}(z), Δμ_R, Δμ''_R(c), τ^R = Δμ_R(c), m^R_{t,a}(c) (zero when E f_t(c|S_t) = 0), α^R_t, V_GH, V_RD, the bias centering of Theorem 5 and the limit matrix M of Lemma C.6; and the extra hypotheses of Lemma D.2 (bounded future second moments at the threshold, density bounds, jump bounds).
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Assumptions 5-6 and eqs. (12)-(14), pp. 8-10; Lemma C.6, p. 54; Lemma D.2, pp. 62-63

import Definitions.hex_a1.hex_86.Def_DynThreshRD_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # Assumptions 5-6 and the constants (12)-(14) of Theorem 5, arXiv:2512.15244v2, pp. 8-10

`Γ^R_t` inside a conditional moment given `(S_t, Z_t, A_t)` is the full future discounted
response `∑_{j=0}^{T-t} γ^j R_{t+j}` (`retFrom`), as in the proof of Lemma C.1 (p. 38), where
`Q^R_{c,t}(s,z,a) = E[Γ^R_{t,∞} | S_t = s, Z_t = z, A_t = a]`.  Conditional moments are computed
from the kernels (`forcedLaw`). -/

variable (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)

/-- The conditional second moment `m^R_{2,t}(s, z, a) = E_{π_c}[(Γ^R_t)^2 | S_t = s, Z_t = z,
A_t = a]`, in `[0, ∞]`. -/
def m2 (R : Resp) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (retFrom T γ R t ω ^ 2) ∂(forcedLaw M c t s z a)

/-- The conditional cross-moment `E_{π_c}[Γ^Y_t Γ^A_t | S_t = s, Z_t = z, A_t = a]`. -/
def crossMoment (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) : ℝ :=
  ∫ ω, retFrom T γ .Y t ω * retFrom T γ .A t ω ∂(forcedLaw M c t s z a)

/-- Assumption 5 (i) on the weighting function: `K : ℝ → [0, ∞)` is continuous, supported on
`[-1, 1]`, and not identically zero on `[0, 1]` (the only arguments `K(|Z - c|/h)` uses). -/
def KernelOK (K : ℝ → ℝ) : Prop :=
  Continuous K ∧ (∀ u, 0 ≤ K u) ∧ (∀ u, 1 < |u| → K u = 0) ∧ ∃ u ∈ Icc (0 : ℝ) 1, K u ≠ 0

/-- Assumption 5 (pp. 8-9) with its radius `η` and envelopes `B_{f,t}`, `B_{m2,t}` explicit:
(i) `K` as in `KernelOK`; (ii) `z ↦ m^R_{2,t}(s, z, a)` is continuous at `c` for a.e. `s`, every
`t`, `R`, `a`; (iii) measurable envelopes with `sup_{|z-c| ≤ η} f_t(z|s) ∨ 1 ≤ B_{f,t}(s)` and
`sup_{|z-c| ≤ η} m^Y_{2,t}(s,z,a) ∨ 1 ≤ B_{m2,t}(s)` for a.e. `s`, and
`E_{π_c}[∑_{t=0}^T γ^t B_{m2,t}(S_t) B_{f,t}(S_t)] < ∞`; (iv) `sup_t E_{π_c}[Y_t^2] < ∞`. -/
def Assumption5Env (K : ℝ → ℝ) (η : ℝ) (Bf Bm2 : (t : ℕ) → PHist t → ℝ) : Prop :=
  KernelOK K ∧
  (∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ∀ (R : Resp) (a : Bool),
      ContinuousAt (fun z : ℝ => m2 M T γ c R t (St ω t) (z : EReal) a) c) ∧
  0 < η ∧
  (∀ t : ℕ, (t : ℕ∞) ≤ T → Measurable (Bf t) ∧ Measurable (Bm2 t) ∧
      ∀ᵐ ω ∂(law M c), 1 ≤ Bm2 t (St ω t) ∧ ∀ z : ℝ, |z - c| ≤ η →
        max (f t (St ω t) z) 1 ≤ Bf t (St ω t) ∧
        ∀ a : Bool, m2 M T γ c .Y t (St ω t) (z : EReal) a ≤ ENNReal.ofReal (Bm2 t (St ω t))) ∧
  (∫⁻ ω, ∑' t : ℕ, (if (t : ℕ∞) ≤ T then
      ENNReal.ofReal (γ ^ t * Bm2 t (St ω t) * Bf t (St ω t)) else 0) ∂(law M c)) < ⊤ ∧
  ∃ C : ℝ, ∀ t : ℕ, (t : ℕ∞) ≤ T → ∫⁻ ω, ‖Yt ω t‖ₑ ^ 2 ∂(law M c) ≤ ENNReal.ofReal C

/-- Assumption 5. -/
def Assumption5 (K : ℝ → ℝ) : Prop :=
  ∃ (η : ℝ) (Bf Bm2 : (t : ℕ) → PHist t → ℝ), Assumption5Env M T γ c f K η Bf Bm2

/-- The second derivative of `g` within `[c - η, c + η]`. -/
def d2within (η : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  derivWithin (derivWithin g (Icc (c - η) (c + η))) (Icc (c - η) (c + η)) z

/-- `g` has a second derivative on `[c - η, c + η]` (one-sided at the end points). -/
def TwiceDiffOn (η : ℝ) (g : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ g (Icc (c - η) (c + η)) ∧
    DifferentiableOn ℝ (derivWithin g (Icc (c - η) (c + η))) (Icc (c - η) (c + η))

/-- Assumption 6 (p. 9), relative to the envelopes `B_{f,t}`, `B_{m2,t}` of Assumption 5:
`f_t(·|s)`, `Q^Y_{c,t}(s,·,a)`, `Q^A_{c,t}(s,·,a)` have second derivatives on
`[c - η, c + η]`, with measurable envelopes `B_{f'',t}`, `B_{Q'',t}` of the second derivatives
(each `≥ 1`), `∑_t γ^t E[B_{Q'',t}(S_t) B_{f'',t}(S_t)] < ∞`, the cross-time summability
`∑_t ∑_{t' > t} γ^{t+t'} E[B_{m2,t}^{1/2}(S_t) B_{m2,t'}^{1/2}(S_{t'}) B_{f,t}(S_t) B_{f,t'}(S_{t'})]
< ∞`, and continuity at `c` of the conditional cross-moments for a.e. `s`. -/
def Assumption6 (Bf Bm2 : (t : ℕ) → PHist t → ℝ) : Prop :=
  ∃ η > 0, ∃ Bf2 BQ2 : (t : ℕ) → PHist t → ℝ,
    (∀ t : ℕ, (t : ℕ∞) ≤ T → Measurable (Bf2 t) ∧ Measurable (BQ2 t) ∧
      ∀ s : PHist t,
        TwiceDiffOn c η (f t s) ∧
        (∀ (R : Resp) (a : Bool), TwiceDiffOn c η (fun z : ℝ => Q M T γ c R t s (z : EReal) a)) ∧
        ∀ z ∈ Icc (c - η) (c + η),
          max |d2within c η (f t s) z| 1 ≤ Bf2 t s ∧
          ∀ a : Bool,
            max (max |d2within c η (fun x : ℝ => Q M T γ c .Y t s (x : EReal) a) z|
              |d2within c η (fun x : ℝ => Q M T γ c .A t s (x : EReal) a) z|) 1 ≤ BQ2 t s) ∧
    (∑' t : ℕ, (if (t : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ t) *
        ∫⁻ ω, ENNReal.ofReal (BQ2 t (St ω t) * Bf2 t (St ω t)) ∂(law M c) else 0)) < ⊤ ∧
    (∑' t : ℕ, ∑' t' : ℕ, (if (t : ℕ∞) ≤ T ∧ (t' : ℕ∞) ≤ T ∧ t < t' then
        ENNReal.ofReal (γ ^ (t + t')) *
        ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Bm2 t (St ω t)) * Real.sqrt (Bm2 t' (St ω t')) *
          Bf t (St ω t) * Bf t' (St ω t')) ∂(law M c) else 0)) < ⊤ ∧
    ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ∀ a : Bool,
      ContinuousAt (fun z : ℝ => crossMoment M T γ c t (St ω t) (z : EReal) a) c

/-- Assumptions 5 and 6 together, Assumption 6 using the envelopes of Assumption 5. -/
def Assumptions56 (K : ℝ → ℝ) : Prop :=
  ∃ (η : ℝ) (Bf Bm2 : (t : ℕ) → PHist t → ℝ),
    Assumption5Env M T γ c f K η Bf Bm2 ∧ Assumption6 M T γ c f Bf Bm2

/-! ## Kernel constants -/

/-- `κ_j = ∫_0^1 u^j K(u) du`. -/
def kappa (K : ℝ → ℝ) (j : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ j * K u

/-- `ρ_j = ∫_0^1 u^j K(u)^2 du`. -/
def rho (K : ℝ → ℝ) (j : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ j * K u ^ 2

/-- `ξ_1 = (κ_2^2 - κ_1 κ_3)/(κ_0 κ_2 - κ_1^2)`. -/
def xi1 (K : ℝ → ℝ) : ℝ :=
  (kappa K 2 ^ 2 - kappa K 1 * kappa K 3) / (kappa K 0 * kappa K 2 - kappa K 1 ^ 2)

/-- `ξ_2 = (κ_2^2 ρ_0 - 2 κ_1 κ_2 ρ_1 + κ_1^2 ρ_2)/(κ_0 κ_2 - κ_1^2)^2`. -/
def xi2 (K : ℝ → ℝ) : ℝ :=
  (kappa K 2 ^ 2 * rho K 0 - 2 * kappa K 1 * kappa K 2 * rho K 1 + kappa K 1 ^ 2 * rho K 2) /
    (kappa K 0 * kappa K 2 - kappa K 1 ^ 2) ^ 2

/-! ## The density-weighted response functions (12) and the variance (13)-(14) -/

/-- `F(z) = ∑_{t=0}^T γ^t E_{π_c}[f_t(z | S_t)]`. -/
def Fdens (z : ℝ) : ℝ := dsum T γ (fun t => ∫ ω, f t (St ω t) z ∂(law M c))

/-- `μ_{R,a}(z) = ∑_t γ^t E[Q^R_{c,t}(S_t, z, a) f_t(z|S_t)] / ∑_t γ^t E[f_t(z|S_t)]` (12). -/
def muRa (R : Resp) (a : Bool) (z : ℝ) : ℝ :=
  dsum T γ (fun t => ∫ ω, Q M T γ c R t (St ω t) (z : EReal) a * f t (St ω t) z ∂(law M c)) /
    Fdens M T γ c f z

/-- `Δμ_R(z) = μ_{R,1}(z) - μ_{R,0}(z)`. -/
def dmu (R : Resp) (z : ℝ) : ℝ := muRa M T γ c f R true z - muRa M T γ c f R false z

/-- `Δμ''_R(c) = μ''_{R,1}(c) - μ''_{R,0}(c)`. -/
def dmu2 (R : Resp) : ℝ :=
  iteratedDeriv 2 (muRa M T γ c f R true) c - iteratedDeriv 2 (muRa M T γ c f R false) c

/-- `τ^R = Δμ_R(c)` (14), the limit (B.13) of the population optimizers. -/
def tauR (R : Resp) : ℝ := dmu M T γ c f R c

/-- `m^R_{t,a}(c) = E[Q^R_{c,t}(S_t, c, a) f_t(c|S_t)] / E[f_t(c|S_t)]`, which is `0` when the
denominator is `0` (the convention of (14); also Lean's `x / 0 = 0`). -/
def mta (R : Resp) (t : ℕ) (a : Bool) : ℝ :=
  (∫ ω, Q M T γ c R t (St ω t) (c : EReal) a * f t (St ω t) c ∂(law M c)) /
    ∫ ω, f t (St ω t) c ∂(law M c)

/-- The population fixed effects `α^R_t = (m^R_{t,1}(c) + m^R_{t,0}(c) - Δμ_R(c))/2` (14). -/
def alphaR (R : Resp) (t : ℕ) : ℝ :=
  (mta M T γ c f R t true + mta M T γ c f R t false - dmu M T γ c f R c) / 2

/-- `a ∈ {0, 1}` as a real number. -/
def bval (a : Bool) : ℝ := if a then 1 else 0

/-- `E_{π_c}[(Γ^G_t - α^G_t - a τ^G)(Γ^H_t - α^H_t - a τ^H) | S_t = s, Z_t = c, A_t = a]`. -/
def condCross (G H : Resp) (t : ℕ) (s : PHist t) (a : Bool) : ℝ :=
  ∫ ω, (retFrom T γ G t ω - alphaR M T γ c f G t - bval a * tauR M T γ c f G) *
      (retFrom T γ H t ω - alphaR M T γ c f H t - bval a * tauR M T γ c f H)
    ∂(forcedLaw M c t s (c : EReal) a)

/-- `V_GH = ξ_2 / F(c)^2 ∑_{t=0}^T ∑_{a=0}^1 γ^{2t} E[E[(Γ^G_t - α^G_t - aτ^G)(Γ^H_t - α^H_t -
aτ^H) | S_t, Z_t = c, A_t = a] f_t(c|S_t)]` (14). -/
def VGH (K : ℝ → ℝ) (G H : Resp) : ℝ :=
  xi2 K / Fdens M T γ c f c ^ 2 *
    dsum T (γ ^ 2) (fun t => ∑ a : Bool,
      ∫ ω, condCross M T γ c f G H t (St ω t) a * f t (St ω t) c ∂(law M c))

/-- `V_RD = (V_YY + τ_RD^2 V_AA - 2 τ_RD V_YA)/(Δμ_A(c))^2` (13), with `τ_RD` the ratio (9). -/
def VRD (K : ℝ → ℝ) : ℝ :=
  (VGH M T γ c f K .Y .Y + ratio9 M T γ c f ^ 2 * VGH M T γ c f K .A .A -
      2 * ratio9 M T γ c f * VGH M T γ c f K .Y .A) / dmu M T γ c f .A c ^ 2

/-- The centering of the bias term of Theorem 5,
`(1/2) h^2 ξ_1 (Δμ''_Y(c) - τ_RD Δμ''_A(c)) / Δμ_A(c)`. -/
def biasRD (K : ℝ → ℝ) (h : ℝ) : ℝ :=
  1 / 2 * h ^ 2 * xi1 K * (dmu2 M T γ c f .Y - ratio9 M T γ c f * dmu2 M T γ c f .A) /
    dmu M T γ c f .A c

/-- The limit matrix `M` of Lemma C.6:
`[[κ_0, κ_1, κ_1], [κ_1, 2κ_2, κ_2], [κ_1, κ_2, κ_2]] - (2κ_0)^{-1} (κ_0, 0, κ_1)^T (κ_0, 0, κ_1)`. -/
def Mlim (K : ℝ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![kappa K 0, kappa K 1, kappa K 1;
     kappa K 1, 2 * kappa K 2, kappa K 2;
     kappa K 1, kappa K 2, kappa K 2] -
  (1 / (2 * kappa K 0)) • Matrix.vecMulVec ![kappa K 0, 0, kappa K 1] ![kappa K 0, 0, kappa K 1]

/-- Hypothesis (i) of Lemma D.2: `E_{π_c}[Y_{t+j}^2 | S_t, Z_t = c, A_t = a] ≤ M` almost surely,
for all `t, j ≥ 0` (within the horizon) and `a = 0, 1`. -/
def BoundedFutureMoments (Mb : ℝ) : Prop :=
  ∀ t j : ℕ, ((t + j : ℕ) : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ∀ a : Bool,
    ∫⁻ ω', ‖Yt ω' (t + j)‖ₑ ^ 2 ∂(forcedLaw M c t (St ω t) (c : EReal) a) ≤ ENNReal.ofReal Mb

/-- Hypothesis (ii) of Lemma D.2: `f_lo ≤ f_t(c | S_t) ≤ f_hi` almost surely, for all `t`. -/
def DensityBoundsAt (flo fhi : ℝ) : Prop :=
  ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), flo ≤ f t (St ω t) c ∧ f t (St ω t) c ≤ fhi

/-- The additional hypothesis of the last claim of Lemma D.2: for a.e. `s_t` and all `t`,
`Q^A_{c,t}(s_t,c,1) - Q^A_{c,t}(s_t,c,0) ≥ q` and
`|Q^Y_{c,t}(s_t,c,1) - Q^Y_{c,t}(s_t,c,0)| ≤ L (Q^A_{c,t}(s_t,c,1) - Q^A_{c,t}(s_t,c,0))`. -/
def JumpBounds (q L : ℝ) : Prop :=
  ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c),
    q ≤ dQ M T γ c .A t (St ω t) ∧ |dQ M T γ c .Y t (St ω t)| ≤ L * dQ M T γ c .A t (St ω t)

end DynThreshRD

end


