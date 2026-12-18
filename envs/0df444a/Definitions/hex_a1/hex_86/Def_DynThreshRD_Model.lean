-- Prove2me | Definitions.hex_a1.hex_86.Def_DynThreshRD_Model
-- name    : DynThreshRD_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:50.775191+00:00
-- url     : https://prove2.me/theorems/a186c68e-4f06-5e3d-9a1d-5e2799289505
-- title:
--   The dynamic thresholding model: g-formula kernels, threshold-policy trajectory laws, policy values, Q-functions, Assumptions 3-4, conditions (8) and the ratio (9)
-- statement:
--   A dynamic thresholding model consists of policy-independent kernels P[Z_t | S_t] on ℝ ∪ {-∞} and P[Y_t | S_t, Z_t, A_t] on ℝ (defined for both actions), for every period t, where S_t = (Z_0, A_0, Y_0, ..., Z_{t-1}, A_{t-1}, Y_{t-1}). Under the threshold policy π_c (A_t = 1{Z_t ≥ c}) the trajectory law P_{π_c} is the Ionescu-Tulcea measure of the g-formula (3). The policy values are V^R(π_c) = E_{π_c}[∑_{t=0}^T γ^t R_t] (5) for R ∈ {Y, A} and horizon T ∈ ℕ ∪ {∞}; the marginal policy effect (6) is τ_RD = ∂_c V^Y / ∂_c V^A. The Q-function Q^R_{c,t}(s, z, a) is the expected discounted future response from history s, running variable z and imposed action a at time t, with π_c afterwards, computed from the kernels. A density f_t(·|s) of the restriction of P[Z_t ∈ · | S_t = s] to ℝ gives Assumption 3 (continuity at c a.s., positive expected discounted density at c) and Assumption 4 (continuity of the Q-functions at c a.s., positive expected discounted Q^A jump); the integrability conditions (8) bound the conditional discounted absolute outcomes uniformly in t, the history and cutoffs near c, and the density-weighted Q^Y jumps near c. The ratio (9) is ∑_t γ^t E[ΔQ^Y f_t(c|S_t)] / ∑_t γ^t E[ΔQ^A f_t(c|S_t)]. Standing convention: 0 < γ ≤ 1, and γ < 1 if T = ∞.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Sections 1.2-2, pp. 3-7, eqs. (3), (5), (6), (8), (9), Assumptions 1-4

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # The dynamic thresholding model (g-formula kernels), arXiv:2512.15244v2, Section 1.2

One period's observation is `(Z_t, A_t, Y_t)`.  The running variable `Z_t ∈ ℝ ∪ {-∞}` is an
`EReal` (`⊥` is `-∞`; the model puts no mass on `⊤`), the action `A_t` is a `Bool`
(`true` = treated), and the outcome `Y_t` is real.  The history
`S_t = (Z_0, A_0, Y_0, …, Z_{t-1}, A_{t-1}, Y_{t-1})` is a function `Fin t → Obs`, with
`S_0` the empty history.  -/

/-- One period's observation `(Z_t, A_t, Y_t)`. -/
abbrev Obs := EReal × Bool × ℝ

/-- The observed history `S_t` before period `t`. -/
abbrev PHist (t : ℕ) := Fin t → Obs

/-- The g-formula model (3) of Assumption 2: policy-independent kernels
`P[Z_t | S_t]` on `ℝ ∪ {-∞}` and `P[Y_t | S_t, Z_t, A_t]` on `ℝ`, the latter defined for both
actions.  The kernels are indexed by every `t : ℕ`; for a finite horizon `T` the kernels after
`T` are an arbitrary extension on which no quantity of the paper depends. -/
structure Model where
  /-- `P[Z_t ∈ · | S_t = s]`. -/
  kZ : (t : ℕ) → Kernel (PHist t) EReal
  /-- `P[Y_t ∈ · | S_t = s, Z_t = z, A_t = a]`. -/
  kY : (t : ℕ) → Kernel (PHist t × EReal × Bool) ℝ
  markovZ : ∀ t, IsMarkovKernel (kZ t)
  markovY : ∀ t, IsMarkovKernel (kY t)
  /-- The running variable takes values in `ℝ ∪ {-∞}`. -/
  noTop : ∀ t s, kZ t s {⊤} = 0

attribute [instance] Model.markovZ Model.markovY

/-- The threshold action `1{z ≥ c}` (for `z = -∞` it is `0` whatever `c`). -/
def thr (c : ℝ) (z : EReal) : Bool := decide ((c : EReal) ≤ z)

lemma measurable_thr (c : ℝ) : Measurable (thr c) := by
  apply measurable_to_bool
  have : thr c ⁻¹' {true} = Set.Ici (c : EReal) := by
    ext z; simp [thr]
  rw [this]; exact measurableSet_Ici

/-- The kernel `(s, z) ↦ P[Y_t | S_t = s, Z_t = z, A_t = 1{z ≥ c}]`. -/
noncomputable def kYat (M : Model) (c : ℝ) (t : ℕ) : Kernel (PHist t × EReal) ℝ :=
  (M.kY t).comap (fun p => (p.1, p.2, thr c p.2))
    (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_thr c).comp measurable_snd)))

instance (M : Model) (c : ℝ) (t : ℕ) : IsMarkovKernel (kYat M c t) := by
  unfold kYat; infer_instance

lemma measurable_obsOf (c : ℝ) :
    Measurable (fun p : EReal × ℝ => ((p.1, thr c p.1, p.2) : Obs)) :=
  measurable_fst.prodMk (((measurable_thr c).comp measurable_fst).prodMk measurable_snd)

/-- One step of the data-generating process under the threshold policy `π_c`:
draw `Z_t ~ P[Z_t | S_t]`, set `A_t = 1{Z_t ≥ c}`, draw `Y_t ~ P[Y_t | S_t, Z_t, A_t]`. -/
noncomputable def stepKernel (M : Model) (c : ℝ) (t : ℕ) : Kernel (PHist t) Obs :=
  ((M.kZ t) ⊗ₖ (kYat M c t)).map (fun p : EReal × ℝ => ((p.1, thr c p.1, p.2) : Obs))

instance (M : Model) (c : ℝ) (t : ℕ) : IsMarkovKernel (stepKernel M c t) := by
  unfold stepKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_obsOf c)

/-! Trajectories are elements of `ℕ → Obs`: coordinate `0` is a dummy coordinate (fixed to
`default`), and coordinate `t + 1` is the period-`t` observation `(Z_t, A_t, Y_t)`.  This is the
indexing of Mathlib's Ionescu-Tulcea kernel `ProbabilityTheory.Kernel.traj`. -/

/-- Forget the dummy coordinate of a Mathlib trajectory prefix. -/
def dropDummy (t : ℕ) (x : (i : Iic t) → Obs) : PHist t :=
  fun j => x ⟨j.1 + 1, by have := j.2; simp only [Finset.mem_Iic]; omega⟩

lemma measurable_dropDummy (t : ℕ) : Measurable (dropDummy t) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

/-- Put a paper history in a Mathlib trajectory prefix (dummy coordinate `default`). -/
def liftHist (t : ℕ) (s : PHist t) : (i : Iic t) → Obs :=
  fun i => if h : i.1 = 0 then default else
    s ⟨i.1 - 1, by have := Finset.mem_Iic.mp i.2; omega⟩

/-- The one-step kernels in Mathlib's trajectory indexing. -/
noncomputable def trajKernel (M : Model) (c : ℝ) (t : ℕ) :
    Kernel ((i : Iic t) → Obs) Obs :=
  (stepKernel M c t).comap (dropDummy t) (measurable_dropDummy t)

instance (M : Model) (c : ℝ) (t : ℕ) : IsMarkovKernel (trajKernel M c t) := by
  unfold trajKernel; infer_instance

/-- The trajectory law `P_{π_c}` of one unit under the threshold policy `π_c` (Assumptions 1
and 2): the Ionescu-Tulcea measure of the g-formula (3), for finite and infinite horizons. -/
noncomputable def law (M : Model) (c : ℝ) : Measure (ℕ → Obs) :=
  Kernel.trajMeasure (X := fun _ => Obs) (Measure.dirac default) (trajKernel M c)

instance (M : Model) (c : ℝ) : IsProbabilityMeasure (law M c) := by
  unfold law; infer_instance

/-- `Z_t` on a trajectory. -/
def Zt (ω : ℕ → Obs) (t : ℕ) : EReal := (ω (t + 1)).1
/-- `A_t ∈ {0, 1}` on a trajectory. -/
def At (ω : ℕ → Obs) (t : ℕ) : ℝ := if (ω (t + 1)).2.1 then 1 else 0
/-- `Y_t` on a trajectory. -/
def Yt (ω : ℕ → Obs) (t : ℕ) : ℝ := (ω (t + 1)).2.2
/-- The history `S_t` on a trajectory. -/
def St (ω : ℕ → Obs) (t : ℕ) : PHist t := fun j => ω (j.1 + 1)

/-- The two responses `R ∈ {Y, A}`. -/
inductive Resp
  | Y
  | A
  deriving DecidableEq

/-- `R_t` on a trajectory. -/
def Resp.at : Resp → (ℕ → Obs) → ℕ → ℝ
  | .Y => Yt
  | .A => At

/-- `∑_{t=0}^{T} γ^t x_t` for a horizon `T ∈ ℕ ∪ {∞}`: a finite sum for finite `T` and the
series for `T = ∞` (Lean's `tsum`, `0` for a non-summable series). -/
noncomputable def dsum (T : ℕ∞) (γ : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, if (t : ℕ∞) ≤ T then γ ^ t * x t else 0

/-- The policy value (5): `V^R(π_{c'}) = E_{π_{c'}}[∑_{t=0}^T γ^t R_t]`. -/
noncomputable def value (M : Model) (T : ℕ∞) (γ : ℝ) (R : Resp) (c' : ℝ) : ℝ :=
  ∫ ω, dsum T γ (fun t => R.at ω t) ∂(law M c')

/-- The dynamic marginal policy effect (6): `τ_RD = (∂/∂c) V^Y(π_c) / (∂/∂c) V^A(π_c)`. -/
noncomputable def tauRD6 (M : Model) (T : ℕ∞) (γ : ℝ) (c : ℝ) : ℝ :=
  deriv (value M T γ .Y) c / deriv (value M T γ .A) c

/-- The conditional law of the whole trajectory given `S_t = s` under `π_c`, built from the
kernels (Ionescu-Tulcea kernel started at time `t`). -/
noncomputable def contLaw (M : Model) (c : ℝ) (t : ℕ) (s : PHist t) : Measure (ℕ → Obs) :=
  Kernel.traj (X := fun _ => Obs) (trajKernel M c) t (liftHist t s)

/-- The law of the trajectory from history `s`, running variable `z` and action `a` at time `t`
(the action `a` imposed at time `t`, whether or not `a = 1{z ≥ c}`), and the policy `π_c` at
every later time.  This is the kernel-defined continuation, defined for both actions. -/
noncomputable def forcedLaw (M : Model) (c : ℝ) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    Measure (ℕ → Obs) :=
  (M.kY t (s, z, a)).bind (fun y => contLaw M c (t + 1) (Fin.snoc s (z, a, y)))

/-- The discounted future response from time `t`, `∑_{j=0}^{T-t} γ^j R_{t+j}` (a series when
`T = ∞`; empty when `t > T`). -/
noncomputable def retFrom (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) (ω : ℕ → Obs) : ℝ :=
  ∑' j : ℕ, if ((t + j : ℕ) : ℕ∞) ≤ T then γ ^ j * R.at ω (t + j) else 0

/-- `∑_{j=0}^{T-t} γ^j |R_{t+j}|` in `[0, ∞]` (no summability needed). -/
noncomputable def absRetFrom (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) (ω : ℕ → Obs) : ℝ≥0∞ :=
  ∑' j : ℕ, if ((t + j : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ j) * ‖R.at ω (t + j)‖ₑ else 0

/-- The Q-function `Q^R_{c,t}(s, z, a) = E_{π_c}[∑_{j=0}^{T-t} γ^j R_{t+j} | S_t = s, Z_t = z,
A_t = a]`, computed from the policy-independent kernels (so it is defined at both actions). -/
noncomputable def Q (M : Model) (T : ℕ∞) (γ : ℝ) (c : ℝ) (R : Resp) (t : ℕ) (s : PHist t)
    (z : EReal) (a : Bool) : ℝ :=
  ∫ ω, retFrom T γ R t ω ∂(forcedLaw M c t s z a)

/-- The Q-function jump at the cutoff, `Q^R_{c,t}(s, c, 1) - Q^R_{c,t}(s, c, 0)`. -/
noncomputable def dQ (M : Model) (T : ℕ∞) (γ : ℝ) (c : ℝ) (R : Resp) (t : ℕ) (s : PHist t) : ℝ :=
  Q M T γ c R t s c true - Q M T γ c R t s c false

/-- Density data for Assumption 3: `f t s` is a density of the restriction to `ℝ` of
`P[Z_t ∈ · | S_t = s]` for every period `t ≤ T` and history `s`.  Hence
`f_t(· | s) = f*_t(· | s) P(Z_t > -∞ | S_t = s)` as in Assumption 3. -/
def IsRunningDensity (M : Model) (T : ℕ∞) (f : (t : ℕ) → PHist t → ℝ → ℝ) : Prop :=
  ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, (∀ z, 0 ≤ f t s z) ∧
    ∀ B : Set ℝ, MeasurableSet B →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' B) = ∫⁻ z in B, ENNReal.ofReal (f t s z)

/-- Assumption 3 at the cutoff `c` (p. 6): `f` is the running-variable density, `f_t(· | S_t)`
is continuous at `c` almost surely, and `E_{π_c}[∑_{t=0}^T γ^t f_t(c | S_t)] > 0`. -/
def Assumption3 (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) : Prop :=
  IsRunningDensity M T f ∧
  (∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ContinuousAt (f t (St ω t)) c) ∧
  0 < ∫⁻ ω, ∑' t : ℕ, (if (t : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ t * f t (St ω t) c) else 0)
      ∂(law M c)

/-- Assumption 4 (p. 6): for each `t`, `z ↦ Q^R_{c,t}(s, z, a)` is continuous at `c` for almost
every history `s` (both actions, both responses), and
`E_{π_c}[∑_{t=0}^T γ^t (Q^A_{c,t}(S_t, c, 1) - Q^A_{c,t}(S_t, c, 0)) f_t(c | S_t)] > 0`. -/
def Assumption4 (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) : Prop :=
  (∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ∀ (R : Resp) (a : Bool),
      ContinuousAt (fun z : ℝ => Q M T γ c R t (St ω t) (z : EReal) a) c) ∧
  0 < ∫ ω, dsum T γ (fun t => dQ M T γ c .A t (St ω t) * f t (St ω t) c) ∂(law M c)

/-- The integrability conditions (8) of Theorem 3: for some `η > 0`,
`sup_t sup_{s_t} sup_{|c'-c| ≤ η} E_{π_{c'}}[∑_{j=0}^{T-t} γ^j |Y_{t+j}| | S_t = s_t] < ∞` and
`sup_t sup_{s_t} sup_{|z-c| ≤ η} max{|Q^Y_{c,t}(s_t,z,1) - Q^Y_{c,t}(s_t,z,0)|, 1} f_t(z|s_t) < ∞`.
The suprema range over all periods `t ≤ T` and all histories. -/
def IntegrabilityCond8 (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) : Prop :=
  ∃ η > 0, ∃ B : ℝ,
    (∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ (s : PHist t) (c' : ℝ), |c' - c| ≤ η →
      ∫⁻ ω, absRetFrom T γ .Y t ω ∂(contLaw M c' t s) ≤ ENNReal.ofReal B) ∧
    (∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ (s : PHist t) (z : ℝ), |z - c| ≤ η →
      max |Q M T γ c .Y t s z true - Q M T γ c .Y t s z false| 1 * f t s z ≤ B)

/-- `∑_{t=0}^T γ^t E_{π_c}[(Q^R_{c,t}(S_t, c, 1) - Q^R_{c,t}(S_t, c, 0)) f_t(c | S_t)]`, the
right-hand side of Theorem 3 (minus the policy gradient of `V^R`). -/
noncomputable def gradSum (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (R : Resp) : ℝ :=
  dsum T γ (fun t => ∫ ω, dQ M T γ c R t (St ω t) * f t (St ω t) c ∂(law M c))

/-- The identified ratio (9). -/
noncomputable def ratio9 (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) : ℝ :=
  gradSum M T γ c f .Y / gradSum M T γ c f .A

/-- The standing discount and horizon conventions (5): `0 < γ ≤ 1`, and `γ < 1` if `T = ∞`. -/
def DiscountOK (T : ℕ∞) (γ : ℝ) : Prop := 0 < γ ∧ γ ≤ 1 ∧ (T = ⊤ → γ < 1)

end DynThreshRD

end


