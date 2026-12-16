-- Prove2me | Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
-- name    : Chemotaxis_Paper1_TravelingWaveDefinitions
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:28.764037+00:00
-- url     : https://prove2.me/theorems/ae7d0e00-36f6-511f-a0e7-6cfbbb619406
-- title:
--   Whole-line chemotaxis solutions, wave thresholds, and elliptic convolution
-- statement:
--   The system parameters are real numbers $m,\alpha,\gamma,\chi$ with $m,\alpha,\gamma\ge1$ and no sign restriction on $\chi$. A function $f$ on $\mathbb R$ is bounded if $\exists M\in\mathbb R\ \forall x\in\mathbb R,\ |f(x)|\le M$. The accompanying continuity and boundedness condition uses ordinary continuity, not uniform continuity. On $(0,T)\times\mathbb R$ with $T>0$, a classical solution requires $u$ to be differentiable in time and space and $v$ to be differentiable in space at every point of the strip. The evolution equation is truncated in the supplied definition. A global classical solution is classical on this strip for every $T>0$. Global boundedness of $u$ means $\exists M\in\mathbb R\ \forall t,x\in\mathbb R,\ t\ge0\Rightarrow |u(t,x)|\le M$. An auxiliary fact states that translating both components by any fixed real spatial shift preserves classical solvability on the same strip.
--
--   A traveling wave has $c>0$ and $U(x)>0$ for every $x\in\mathbb R$. Its profiles connect $(1,1)$ at $-\infty$ to $(0,0)$ at $+\infty$ and satisfy, for every $x\in\mathbb R$,
--   $$
--   \begin{aligned}
--   U''+cU'-\chi(U^mV')'+U(1-U^\alpha)&=0,\\
--   V''-V+U^\gamma&=0.
--   \end{aligned}
--   $$
--   Monotonicity additionally requires $U'(x)\le0$ and $V'(x)\le0$ for every $x\in\mathbb R$. With $B=m\gamma|\chi|+\gamma^2|\chi|+\gamma^2$, the speed threshold $c_*$, sensitivity threshold $\chi_*$, and decay rate $\kappa$ are defined by
--   $$
--   c_*=\max\left\{m+m^{-1},\sqrt B+\frac{1}{\sqrt B}\right\},\qquad
--   \chi_*=\min\left\{1,\frac{2m+2\gamma}{m^2+m+2\gamma}\right\},\qquad
--   \kappa(c)=\frac{c-\sqrt{c^2-4}}{2}.
--   $$
--   The auxiliary facts give $c_*\ge2$ and bound $\chi_*$ above by both arguments of the minimum. For $c\ge2$, $\kappa(c)^2-c\kappa(c)+1=0$. For $c>2$, $0<\kappa(c)<1$ and $\kappa(c)+\kappa(c)^{-1}=c$. If $c>c_*$, then $c>2$ and the same strict bounds and reciprocal identity hold. For a real-valued function $u$ on $\mathbb R$ and real $\ell,\mu,x$, the convolution is defined by
--   $$
--   (\mathcal R_{\ell,\mu}u)(x)=\frac{\mu}{2\sqrt\ell}\int_{\mathbb R}e^{-\sqrt\ell\,|x-y|}u(y)\,dy.
--   $$
--   The remaining topics include kernel integrability and integral identities, order properties, evaluations and bounds for constant and exponential inputs, and a further speed quantity. Their full statements are not supplied.
--
--   The solution and wave definitions specify the classes under consideration. The thresholds and decay rate parameterize the wave problem, while the convolution expresses the elliptic response in terms of its spatial input.
-- source:
--   Chemotaxis/Paper1/TravelingWaveDefinitions.lean, lines 34-814, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
/-- Parameters for the parabolic-elliptic chemotaxis system (CM). -/
structure CMParams where
  m : ℝ
  α : ℝ
  γ : ℝ
  χ : ℝ
  hm : 1 ≤ m
  hα : 1 ≤ α
  hγ : 1 ≤ γ
/-- A function is bounded: ∃ M, ∀ x, |f x| ≤ M. -/
def IsBddFun (f : ℝ → ℝ) : Prop := ∃ M : ℝ, ∀ x, |f x| ≤ M
/-- C^b_unif(ℝ): uniformly continuous and bounded functions ℝ → ℝ. -/
def IsCUnifBdd (f : ℝ → ℝ) : Prop := Continuous f ∧ IsBddFun f
/-- A pair (u, v) is a classical solution of (CM) on (0, T). -/
structure IsClassicalSolution (p : CMParams) (T : ℝ) (u v : ℝ → ℝ → ℝ) : Prop where
  hT : 0 < T
  u_smooth : ∀ t x, 0 < t → t < T →
    DifferentiableAt ℝ (u · x) t ∧ DifferentiableAt ℝ (u t) x
  v_smooth : ∀ t x, 0 < t → t < T → DifferentiableAt ℝ (v t) x
  pde_u : ∀ t x, 0 < t → t < T →
    deriv (u · x) t =
      iteratedDeriv 2 (u t) x
      - p.χ * deriv (fun y => (u t y) ^ p.m * deriv (v t) y) x
      + u t x * (1 - (u t x) ^ p.α)
  pde_v : ∀ t x, 0 < t → t < T →
    iteratedDeriv 2 (v t) x - v t x + (u t x) ^ p.γ = 0
def IsGlobalClassicalSolution (p : CMParams) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ T > 0, IsClassicalSolution p T u v
theorem IsClassicalSolution.shift_space
    {p : CMParams} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsClassicalSolution p T u v) (a : ℝ) :
    IsClassicalSolution p T
      (fun t x => u t (x + a)) (fun t x => v t (x + a)) := by
  refine
    { hT := h.hT
      u_smooth := ?_
      v_smooth := ?_
      pde_u := ?_
      pde_v := ?_ }
  · intro t x ht0 htT
    exact
      ⟨(h.u_smooth t (x + a) ht0 htT).1,
        (h.u_smooth t (x + a) ht0 htT).2.comp x
          (differentiableAt_id.add (differentiableAt_const a))⟩
  · intro t x ht0 htT
    exact
      (h.v_smooth t (x + a) ht0 htT).comp x
        (differentiableAt_id.add (differentiableAt_const a))
  · intro t x ht0 htT
    have hU2 := congr_fun (iteratedDeriv_comp_add_const 2 (u t) a) x
    have hV1 : ∀ y,
        deriv (fun z => v t (z + a)) y = deriv (v t) (y + a) := by
      intro y
      exact deriv_comp_add_const (v t) a y
    have hChem :
        deriv
          (fun y => (u t (y + a)) ^ p.m *
            deriv (fun z => v t (z + a)) y) x =
        deriv (fun ξ => (u t ξ) ^ p.m * deriv (v t) ξ) (x + a) := by
      have hfun :
          (fun y => (u t (y + a)) ^ p.m *
            deriv (fun z => v t (z + a)) y) =
          (fun y => (u t (y + a)) ^ p.m * deriv (v t) (y + a)) := by
        ext y
        rw [hV1 y]
      rw [hfun]
      have := congr_fun
        (iteratedDeriv_comp_add_const 1
          (fun ξ => (u t ξ) ^ p.m * deriv (v t) ξ) a) x
      simpa [iteratedDeriv_one] using this
    rw [hU2, hChem]
    exact h.pde_u t (x + a) ht0 htT
  · intro t x ht0 htT
    have hV2 := congr_fun (iteratedDeriv_comp_add_const 2 (v t) a) x
    rw [hV2]
    exact h.pde_v t (x + a) ht0 htT
def IsBoundedGlobal (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ t x, 0 ≤ t → |u t x| ≤ M
/-- A traveling wave solution of (CM) connecting (1,1) and (0,0) with speed c. -/
structure IsTravelingWave (p : CMParams) (c : ℝ) (U V : ℝ → ℝ) : Prop where
  hc : 0 < c
  U_pos : ∀ x, 0 < U x
  ode_U : ∀ x,
    iteratedDeriv 2 U x + c * deriv U x
    - p.χ * deriv (fun y => (U y) ^ p.m * deriv V y) x
    + U x * (1 - (U x) ^ p.α) = 0
  ode_V : ∀ x, iteratedDeriv 2 V x - V x + (U x) ^ p.γ = 0
  lim_neg_inf : Tendsto U atBot (𝓝 1) ∧ Tendsto V atBot (𝓝 1)
  lim_pos_inf : Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0)
def IsMonotoneTravelingWave (p : CMParams) (c : ℝ) (U V : ℝ → ℝ) : Prop :=
  IsTravelingWave p c U V ∧ (∀ x, deriv U x ≤ 0) ∧ (∀ x, deriv V x ≤ 0)
/-- c*_{χ,m,γ} from Theorem 1.1(1), eq (1.13). -/
def cStarLower (p : CMParams) : ℝ :=
  max (1 / p.m + p.m)
    (1 / Real.sqrt (p.m * p.γ * |p.χ| + p.γ ^ 2 * |p.χ| + p.γ ^ 2) +
     Real.sqrt (p.m * p.γ * |p.χ| + p.γ ^ 2 * |p.χ| + p.γ ^ 2))
/-- χ*(m, α, γ) from Theorem 1.1(2), eq (1.17). -/
def chiStar (p : CMParams) : ℝ :=
  min 1 ((2 * p.m + 2 * p.γ) / (p.m ^ 2 + p.m + 2 * p.γ))
/-- κ = (c − √(c² − 4)) / 2, the exponential decay rate. -/
def kappa (c : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 - 4)) / 2
lemma cStarLower_ge_two (p : CMParams) :
    2 ≤ cStarLower p := by
  have hm_pos : 0 < p.m := lt_of_lt_of_le one_pos p.hm
  have htwo_le_m_inv_add_m : 2 ≤ 1 / p.m + p.m := by
    have hsq : 0 ≤ (p.m - 1) ^ 2 := sq_nonneg (p.m - 1)
    field_simp [ne_of_gt hm_pos]
    nlinarith
  exact le_trans htwo_le_m_inv_add_m (le_max_left _ _)
lemma kappa_pos_of_two_lt {c : ℝ} (hc : 2 < c) :
    0 < kappa c := by
  simp only [kappa]
  have hrad_pos : 0 < c ^ 2 - 4 := by nlinarith
  have hsqrt_lt : Real.sqrt (c ^ 2 - 4) < c := by
    have hsq : (Real.sqrt (c ^ 2 - 4)) ^ 2 = c ^ 2 - 4 :=
      Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (c ^ 2 - 4)]
  linarith
lemma two_lt_of_cStarLower_lt {p : CMParams} {c : ℝ}
    (hc : cStarLower p < c) :
    2 < c :=
  lt_of_le_of_lt (cStarLower_ge_two p) hc
lemma kappa_lt_one_of_two_lt {c : ℝ} (hc : 2 < c) :
    kappa c < 1 := by
  simp only [kappa]
  have hsq_lt : (c - 2) ^ 2 < c ^ 2 - 4 := by nlinarith
  have hsqrt_gt : c - 2 < Real.sqrt (c ^ 2 - 4) :=
    Real.lt_sqrt_of_sq_lt hsq_lt
  linarith
lemma kappa_quadratic_eq_zero {c : ℝ} (hc : 2 ≤ c) :
    kappa c ^ 2 - c * kappa c + 1 = 0 := by
  unfold kappa
  have hrad_nonneg : 0 ≤ c ^ 2 - 4 := by nlinarith
  have hsq : (Real.sqrt (c ^ 2 - 4)) ^ 2 = c ^ 2 - 4 :=
    Real.sq_sqrt hrad_nonneg
  nlinarith
lemma kappa_add_inv_eq_of_two_lt {c : ℝ} (hc : 2 < c) :
    kappa c + (kappa c)⁻¹ = c := by
  have hk_pos : 0 < kappa c := kappa_pos_of_two_lt hc
  have hquad : kappa c ^ 2 - c * kappa c + 1 = 0 :=
    kappa_quadratic_eq_zero hc.le
  field_simp [ne_of_gt hk_pos]
  nlinarith
lemma kappa_pos_of_cStarLower_lt {p : CMParams} {c : ℝ}
    (hc : cStarLower p < c) :
    0 < kappa c :=
  kappa_pos_of_two_lt (two_lt_of_cStarLower_lt hc)
lemma kappa_lt_one_of_cStarLower_lt {p : CMParams} {c : ℝ}
    (hc : cStarLower p < c) :
    kappa c < 1 :=
  kappa_lt_one_of_two_lt (two_lt_of_cStarLower_lt hc)
lemma kappa_add_inv_eq_of_cStarLower_lt {p : CMParams} {c : ℝ}
    (hc : cStarLower p < c) :
    kappa c + (kappa c)⁻¹ = c :=
  kappa_add_inv_eq_of_two_lt (two_lt_of_cStarLower_lt hc)
lemma chiStar_le_one (p : CMParams) :
    chiStar p ≤ 1 := by
  unfold chiStar
  exact min_le_left _ _
lemma chiStar_le_ratio (p : CMParams) :
    chiStar p ≤ (2 * p.m + 2 * p.γ) / (p.m ^ 2 + p.m + 2 * p.γ) := by
  unfold chiStar
  exact min_le_right _ _
/-- Ψ(x; u, l, μ) = (μ / (2√l)) ∫ e^{-√l |x-y|} u(y) dy -/
def Psi (u : ℝ → ℝ) (l mu : ℝ) (x : ℝ) : ℝ :=
  mu / (2 * Real.sqrt l) * ∫ y : ℝ, Real.exp (-Real.sqrt l * |x - y|) * u y
lemma kernel_exp_neg_mul_abs_integrable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    MeasureTheory.Integrable (fun y : ℝ => Real.exp (-a * |x - y|)) := by
  let f : ℝ → ℝ := fun y => Real.exp (-a * |x - y|)
  have hleft_eq :
      Set.EqOn (fun y : ℝ => Real.exp (-a * x) * Real.exp (a * y))
        f (Set.Iic x) := by
    intro y hy
    have hyx : y ≤ x := by simpa using hy
    simp only [f]
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), ← Real.exp_add]
    congr 1
    ring
  have hright_eq :
      Set.EqOn (fun y : ℝ => Real.exp (a * x) * Real.exp ((-a) * y))
        f (Set.Ioi x) := by
    intro y hy
    have hxy : x < y := by simpa using hy
    simp only [f]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hxy)), ← Real.exp_add]
    congr 1
    ring
  have hleft : MeasureTheory.IntegrableOn f (Set.Iic x) := by
    have h1 :
        MeasureTheory.IntegrableOn
          (fun y : ℝ => Real.exp (a * y)) (Set.Iic x) :=
      integrableOn_exp_mul_Iic ha x
    have h2 :
        MeasureTheory.IntegrableOn
          (fun y : ℝ => Real.exp (-a * x) * Real.exp (a * y)) (Set.Iic x) :=
      MeasureTheory.Integrable.const_mul h1 (Real.exp (-a * x))
    exact h2.congr_fun hleft_eq measurableSet_Iic
  have hright : MeasureTheory.IntegrableOn f (Set.Ioi x) := by
    have h1 :
        MeasureTheory.IntegrableOn
          (fun y : ℝ => Real.exp ((-a) * y)) (Set.Ioi x) :=
      integrableOn_exp_mul_Ioi (by linarith : -a < (0 : ℝ)) x
    have h2 :
        MeasureTheory.IntegrableOn
          (fun y : ℝ => Real.exp (a * x) * Real.exp ((-a) * y)) (Set.Ioi x) :=
      MeasureTheory.Integrable.const_mul h1 (Real.exp (a * x))
    exact h2.congr_fun hright_eq measurableSet_Ioi
  have hcover : Set.Iic x ∪ Set.Ioi x = (Set.univ : Set ℝ) := by
    ext y
    simp
  rw [← MeasureTheory.integrableOn_univ, ← hcover]
  exact hleft.union hright
lemma integral_exp_neg_mul_abs_sub {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ y : ℝ, Real.exp (-a * |x - y|)) = 2 / a := by
  let f : ℝ → ℝ := fun y => Real.exp (-a * |x - y|)
  have hfi : MeasureTheory.Integrable f :=
    kernel_exp_neg_mul_abs_integrable ha x
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Iic x) measurableSet_Iic hfi
  simp only [Set.compl_Iic] at hsplit
  have hleft_val :
      ∫ y in Set.Iic x, f y = 1 / a := by
    have hleft_eq :
        Set.EqOn (fun y : ℝ => Real.exp (-a * x) * Real.exp (a * y))
          f (Set.Iic x) := by
      intro y hy
      have hyx : y ≤ x := by simpa using hy
      simp only [f]
      rw [abs_of_nonneg (sub_nonneg.mpr hyx), ← Real.exp_add]
      congr 1
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hleft_eq.symm]
    calc
      ∫ y in Set.Iic x, Real.exp (-a * x) * Real.exp (a * y)
          = Real.exp (-a * x) * ∫ y in Set.Iic x, Real.exp (a * y) := by
            exact MeasureTheory.integral_const_mul _ _
      _ = Real.exp (-a * x) * (Real.exp (a * x) / a) := by
            rw [integral_exp_mul_Iic ha x]
      _ = 1 / a := by
            field_simp [ne_of_gt ha]
            rw [← Real.exp_add]
            have hzero : -(a * x) + a * x = 0 := by ring
            rw [hzero, Real.exp_zero]
  have hright_val :
      ∫ y in Set.Ioi x, f y = 1 / a := by
    have hright_eq :
        Set.EqOn (fun y : ℝ => Real.exp (a * x) * Real.exp ((-a) * y))
          f (Set.Ioi x) := by
      intro y hy
      have hxy : x < y := by simpa using hy
      simp only [f]
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hxy)), ← Real.exp_add]
      congr 1
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hright_eq.symm]
    calc
      ∫ y in Set.Ioi x, Real.exp (a * x) * Real.exp ((-a) * y)
          = Real.exp (a * x) * ∫ y in Set.Ioi x, Real.exp ((-a) * y) := by
            exact MeasureTheory.integral_const_mul _ _
      _ = Real.exp (a * x) * (-Real.exp ((-a) * x) / (-a)) := by
            rw [integral_exp_mul_Ioi (by linarith : -a < (0 : ℝ)) x]
      _ = 1 / a := by
            field_simp [ne_of_gt ha]
            rw [← Real.exp_add]
            have hzero : a * x + -(a * x) = 0 := by ring
            rw [hzero, Real.exp_zero]
  calc
    ∫ y : ℝ, f y = (∫ y in Set.Iic x, f y) + (∫ y in Set.Ioi x, f y) :=
      hsplit.symm
    _ = 2 / a := by
      rw [hleft_val, hright_val]
      ring
lemma kernel_mul_bounded_integrable_of_pos
    {u : ℝ → ℝ} {a M : ℝ} (ha : 0 < a) (_hM : 0 ≤ M)
    (hu : ∀ y, |u y| ≤ M) (x : ℝ)
    (hu_meas : AEStronglyMeasurable u MeasureTheory.volume) :
    MeasureTheory.Integrable (fun y => Real.exp (-a * |x - y|) * u y) :=
  (kernel_exp_neg_mul_abs_integrable ha x).mul_bdd hu_meas
    (Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using hu y)
lemma psi_kernel_mul_bounded_integrable
    {u : ℝ → ℝ} {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (hu : ∀ y, |u y| ≤ M) (x : ℝ)
    (hu_meas : AEStronglyMeasurable u MeasureTheory.volume) :
    MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y) :=
  kernel_mul_bounded_integrable_of_pos (Real.sqrt_pos.mpr hl) hM hu x hu_meas
lemma kernel_mul_exp_integrable (k : ℝ) (hk : 0 < k) (hk1 : k < 1) (x : ℝ) :
    MeasureTheory.Integrable (fun y => Real.exp (-1 * |x - y|) * Real.exp (-k * y)) := by
  let f : ℝ → ℝ := fun y => Real.exp (-1 * |x - y|) * Real.exp (-k * y)
  have hleft_eq : Set.EqOn (fun y : ℝ => Real.exp (-x) * Real.exp ((1 - k) * y)) f (Set.Iic x) := by
    intro y hy
    have hyx : y ≤ x := by simpa using hy
    simp only [f]
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hright_eq : Set.EqOn (fun y : ℝ => Real.exp x * Real.exp (-(1 + k) * y)) f (Set.Ioi x) := by
    intro y hy
    have hxy : x < y := by simpa using hy
    simp only [f]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hxy)), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hleft : MeasureTheory.IntegrableOn f (Set.Iic x) := by
    have h1 := integrableOn_exp_mul_Iic (by linarith : (0:ℝ) < 1 - k) x
    have h2 := h1.const_mul (Real.exp (-x))
    exact MeasureTheory.IntegrableOn.congr_fun h2 hleft_eq measurableSet_Iic
  have hright : MeasureTheory.IntegrableOn f (Set.Ioi x) := by
    have h1 := integrableOn_exp_mul_Ioi (by linarith : -(1 + k) < (0:ℝ)) x
    have h2 := h1.const_mul (Real.exp x)
    exact MeasureTheory.IntegrableOn.congr_fun h2 hright_eq measurableSet_Ioi
  have hcover : Set.Iic x ∪ Set.Ioi x = (Set.univ : Set ℝ) := by
    ext y; simp
  rw [← MeasureTheory.integrableOn_univ, ← hcover]
  exact hleft.union hright
theorem Psi_nonneg {u : ℝ → ℝ} {l mu : ℝ} (_hl : 0 < l) (hmu : 0 < mu)
    (hu : ∀ x, 0 ≤ u x) (x : ℝ) : 0 ≤ Psi u l mu x := by
  unfold Psi
  apply mul_nonneg
  · exact div_nonneg (le_of_lt hmu) (mul_nonneg (by norm_num) (Real.sqrt_nonneg l))
  · exact MeasureTheory.integral_nonneg (fun y => mul_nonneg (Real.exp_nonneg _) (hu y))
theorem Psi_mono {u v : ℝ → ℝ} {l mu : ℝ} (hl : 0 < l) (hmu : 0 < mu)
    (huv : ∀ x, u x ≤ v x) (x : ℝ)
    (hiu : MeasureTheory.Integrable (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y))
    (hiv : MeasureTheory.Integrable (fun y => Real.exp (-Real.sqrt l * |x - y|) * v y)) :
    Psi u l mu x ≤ Psi v l mu x := by
  have _ := hl
  unfold Psi
  apply mul_le_mul_of_nonneg_left
  · exact MeasureTheory.integral_mono hiu hiv (fun y =>
      mul_le_mul_of_nonneg_left (huv y) (Real.exp_nonneg _))
  · exact div_nonneg (le_of_lt hmu) (mul_nonneg (by norm_num) (Real.sqrt_nonneg l))
theorem Psi_kernel_splitting {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (_hu_nonneg : ∀ y, 0 ≤ u y) (x : ℝ) :
    Psi u 1 1 x =
      1 / 2 * (Real.exp (-1 * x) *
          (∫ y in Set.Iic x, Real.exp (1 * y) * u y) +
        Real.exp (1 * x) *
          (∫ y in Set.Ioi x, Real.exp (-1 * y) * u y)) := by
  let A : ℝ :=
    Real.exp (-1 * x) * (∫ y in Set.Iic x, Real.exp (1 * y) * u y)
  let B : ℝ :=
    Real.exp (1 * x) * (∫ y in Set.Ioi x, Real.exp (-1 * y) * u y)
  obtain ⟨M, hMbound⟩ := hu.2
  have hM_nonneg : 0 ≤ M := by
    exact le_trans (abs_nonneg (u 0)) (hMbound 0)
  have hiu :
      Integrable
        (fun y : ℝ => Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y) := by
    exact psi_kernel_mul_bounded_integrable (by norm_num : (0 : ℝ) < 1)
      hM_nonneg hMbound x hu.1.aestronglyMeasurable
  have hkernel_split :
      (∫ y : ℝ, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y) = A + B := by
    have hsplit :=
      MeasureTheory.integral_add_compl (s := Set.Iic x) measurableSet_Iic hiu
    simp only [Set.compl_Iic] at hsplit
    have hleft :
        ∫ y in Set.Iic x, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y = A := by
      have hleft_eq :
          Set.EqOn
            (fun y : ℝ => Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y)
            (fun y : ℝ => Real.exp (-1 * x) * (Real.exp (1 * y) * u y))
            (Set.Iic x) := by
        intro y hy
        have hyx : y ≤ x := by simpa using hy
        change
          Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y =
            Real.exp (-1 * x) * (Real.exp (1 * y) * u y)
        rw [Real.sqrt_one, abs_of_nonneg (sub_nonneg.mpr hyx)]
        rw [show -1 * (x - y) = -1 * x + 1 * y by ring, Real.exp_add]
        ring
      calc
        ∫ y in Set.Iic x, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y
            = ∫ y in Set.Iic x,
                Real.exp (-1 * x) * (Real.exp (1 * y) * u y) := by
              exact MeasureTheory.setIntegral_congr_fun measurableSet_Iic hleft_eq
        _ = Real.exp (-1 * x) * ∫ y in Set.Iic x, Real.exp (1 * y) * u y := by
              exact MeasureTheory.integral_const_mul _ _
        _ = A := by rfl
    have hright :
        ∫ y in Set.Ioi x, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y = B := by
      have hright_eq :
          Set.EqOn
            (fun y : ℝ => Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y)
            (fun y : ℝ => Real.exp (1 * x) * (Real.exp (-1 * y) * u y))
            (Set.Ioi x) := by
        intro y hy
        have hxy : x < y := by simpa using hy
        change
          Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y =
            Real.exp (1 * x) * (Real.exp (-1 * y) * u y)
        rw [Real.sqrt_one, abs_of_nonpos (sub_nonpos.mpr (le_of_lt hxy))]
        rw [show -1 * -(x - y) = 1 * x + -1 * y by ring, Real.exp_add]
        ring
      calc
        ∫ y in Set.Ioi x, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y
            = ∫ y in Set.Ioi x,
                Real.exp (1 * x) * (Real.exp (-1 * y) * u y) := by
              exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hright_eq
        _ = Real.exp (1 * x) * ∫ y in Set.Ioi x, Real.exp (-1 * y) * u y := by
              exact MeasureTheory.integral_const_mul _ _
        _ = B := by rfl
    calc
      ∫ y : ℝ, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y
          = (∫ y in Set.Iic x, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y) +
              (∫ y in Set.Ioi x, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y) :=
            hsplit.symm
      _ = A + B := by rw [hleft, hright]
  unfold Psi
  rw [hkernel_split]
  dsimp only [A, B]
  simp only [Real.sqrt_one]
  ring
 lemma integral_exp_neg_abs : ∫ x : ℝ, Real.exp (-|x|) = 2 := by
  have h := @integral_comp_abs (fun t => Real.exp (-t))
  linarith [integral_exp_neg_Ioi_zero]
 lemma integral_exp_neg_abs_sub (x : ℝ) :
    ∫ y : ℝ, Real.exp (-|x - y|) = 2 := by
  have h : (fun y : ℝ => Real.exp (-|x - y|)) = (fun y => Real.exp (-|y + (-x)|)) := by
    ext y; congr 2; rw [abs_sub_comm]; ring_nf
  rw [h, integral_add_right_eq_self (fun z => Real.exp (-|z|)) (-x), integral_exp_neg_abs]
theorem Psi_const {c : ℝ} (_hc : 0 ≤ c) (x : ℝ) :
    Psi (fun _ : ℝ => c) 1 1 x = c := by
  simp only [Psi, Real.sqrt_one, mul_one]
  rw [show (fun y : ℝ => Real.exp (-1 * |x - y|) * c) =
    (fun y => c * Real.exp (-|x - y|)) from by ext y; ring_nf]
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_abs_sub x]
  ring
theorem Psi_const_general {c l mu : ℝ} (hl : 0 < l) (x : ℝ) :
    Psi (fun _ : ℝ => c) l mu x = (mu / l) * c := by
  have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  simp only [Psi]
  rw [show (fun y : ℝ => Real.exp (-Real.sqrt l * |x - y|) * c) =
    (fun y => c * Real.exp (-Real.sqrt l * |x - y|)) from by ext y; ring]
  rw [MeasureTheory.integral_const_mul,
    integral_exp_neg_mul_abs_sub hsqrt_pos x]
  have hsqrt_sq : Real.sqrt l * Real.sqrt l = l := by
    rw [← sq]
    exact Real.sq_sqrt hl.le
  calc
    mu / (2 * Real.sqrt l) * (c * (2 / Real.sqrt l))
        = (mu / (Real.sqrt l * Real.sqrt l)) * c := by
          field_simp [ne_of_gt hsqrt_pos]
    _ = (mu / l) * c := by
          rw [hsqrt_sq]
theorem Psi_le_const_general_of_le {u : ℝ → ℝ} {l mu M : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hM : 0 ≤ M)
    (huM : ∀ y, u y ≤ M) (x : ℝ)
    (hiu : MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y)) :
    Psi u l mu x ≤ (mu / l) * M := by
  have hconst_int :
      MeasureTheory.Integrable
        (fun y =>
          Real.exp (-Real.sqrt l * |x - y|) *
            (fun _ : ℝ => M) y) := by
    exact psi_kernel_mul_bounded_integrable hl hM
      (fun _ => by simp [abs_of_nonneg hM])
      x aestronglyMeasurable_const
  calc
    Psi u l mu x ≤ Psi (fun _ : ℝ => M) l mu x :=
      Psi_mono hl hmu huM x hiu hconst_int
    _ = (mu / l) * M := Psi_const_general hl x
theorem Psi_le_const_general_of_nonneg_le {u : ℝ → ℝ} {l mu M : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hM : 0 ≤ M)
    (hu_cont : Continuous u)
    (hu_nonneg : ∀ y, 0 ≤ u y)
    (huM : ∀ y, u y ≤ M) (x : ℝ) :
    Psi u l mu x ≤ (mu / l) * M := by
  have hiu :
      MeasureTheory.Integrable
        (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y) := by
    exact psi_kernel_mul_bounded_integrable hl hM
      (fun y => by
        rw [abs_of_nonneg (hu_nonneg y)]
        exact huM y)
      x hu_cont.aestronglyMeasurable
  exact Psi_le_const_general_of_le hl hmu hM huM x hiu
 lemma exp_kernel_left_eq (x y k : ℝ) (hy : y ≤ x) :
    Real.exp (-|x - y|) * Real.exp (-k * y) = Real.exp (-x) * Real.exp ((1 - k) * y) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hy), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
 lemma exp_kernel_right_eq (x y k : ℝ) (hy : x < y) :
    Real.exp (-|x - y|) * Real.exp (-k * y) = Real.exp x * Real.exp (-(1 + k) * y) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy)), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
 lemma integral_exp_kernel_exp {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (x : ℝ) :
    (∫ y : ℝ, Real.exp (-|x - y|) * Real.exp (-k * y)) =
      2 * (1 / (1 - k ^ 2) * Real.exp (-k * x)) := by
  have hkpos : 0 < 1 - k := by linarith
  have hkneg : -(1 + k) < 0 := by linarith
  have hk1p_pos : 0 < 1 + k := by linarith
  -- Integrability
  have hfi : MeasureTheory.Integrable (fun y => Real.exp (-|x - y|) * Real.exp (-k * y)) := by
    have h := kernel_mul_exp_integrable k hk hk1 x
    rwa [show (fun y => Real.exp (-1 * |x - y|) * Real.exp (-k * y)) =
      (fun y => Real.exp (-|x - y|) * Real.exp (-k * y)) from by
        ext y; norm_num] at h
  -- Split
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Iic x) measurableSet_Iic hfi
  simp only [Set.compl_Iic] at hsplit
  -- Left value
  have hleft_val : ∫ y in Set.Iic x, Real.exp (-|x - y|) * Real.exp (-k * y) =
      Real.exp (-k * x) / (1 - k) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic (fun y hy =>
      exp_kernel_left_eq x y k hy)]
    calc ∫ y in Set.Iic x, Real.exp (-x) * Real.exp ((1 - k) * y)
        = Real.exp (-x) * ∫ y in Set.Iic x, Real.exp ((1 - k) * y) := by
          exact MeasureTheory.integral_const_mul _ _
      _ = Real.exp (-x) * (Real.exp ((1 - k) * x) / (1 - k)) := by rw [integral_exp_mul_Iic hkpos x]
      _ = Real.exp (-k * x) / (1 - k) := by
          rw [show Real.exp (-x) * (Real.exp ((1 - k) * x) / (1 - k)) =
            (Real.exp (-x) * Real.exp ((1 - k) * x)) / (1 - k) from by ring,
            ← Real.exp_add]; congr 1; ring_nf
  -- Right value
  have hright_val : ∫ y in Set.Ioi x, Real.exp (-|x - y|) * Real.exp (-k * y) =
      Real.exp (-k * x) / (1 + k) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
      exp_kernel_right_eq x y k hy)]
    calc ∫ y in Set.Ioi x, Real.exp x * Real.exp (-(1 + k) * y)
        = Real.exp x * ∫ y in Set.Ioi x, Real.exp (-(1 + k) * y) := by
          exact MeasureTheory.integral_const_mul _ _
      _ = Real.exp x * (-Real.exp (-(1 + k) * x) / (-(1 + k))) := by
        rw [integral_exp_mul_Ioi hkneg x]
      _ = Real.exp (-k * x) / (1 + k) := by
          have hne : (1 : ℝ) + k ≠ 0 := by linarith
          field_simp [hne]
          rw [← Real.exp_add]; congr 1; ring
  -- Combine
  calc ∫ y, Real.exp (-|x - y|) * Real.exp (-k * y)
      = (∫ y in Set.Iic x, _) + (∫ y in Set.Ioi x, _) := hsplit.symm
    _ = Real.exp (-k * x) / (1 - k) + Real.exp (-k * x) / (1 + k) := by rw [hleft_val, hright_val]
    _ = 2 * (1 / (1 - k ^ 2) * Real.exp (-k * x)) := by
        have h1 : (1 : ℝ) - k ≠ 0 := by linarith
        have h2 : (1 : ℝ) + k ≠ 0 := by linarith
        have hden : (1 : ℝ) - k ^ 2 ≠ 0 := by nlinarith [mul_pos hkpos hk1p_pos]
        field_simp [h1, h2, hden]; ring
theorem Psi_exp {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (x : ℝ) :
    Psi (fun y : ℝ => Real.exp (-k * y)) 1 1 x =
      1 / (1 - k ^ 2) * Real.exp (-k * x) := by
  simp only [Psi, Real.sqrt_one, mul_one]
  rw [show (fun y : ℝ => Real.exp (-1 * |x - y|) * Real.exp (-k * y)) =
    (fun y => Real.exp (-|x - y|) * Real.exp (-k * y)) from by ext y; ring_nf]
  rw [integral_exp_kernel_exp hk hk1 x]
  ring
theorem Psi_le_exp_of_le {u : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) (hk1 : k < 1)
    (huexp : ∀ y, u y ≤ Real.exp (-k * y)) (x : ℝ)
    (hiu : MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt 1 * |x - y|) * u y)) :
    Psi u 1 1 x ≤ 1 / (1 - k ^ 2) * Real.exp (-k * x) := by
  have hexp_int :
      MeasureTheory.Integrable
        (fun y =>
          Real.exp (-Real.sqrt 1 * |x - y|) *
            (fun y : ℝ => Real.exp (-k * y)) y) := by
    simpa [Real.sqrt_one] using kernel_mul_exp_integrable k hk hk1 x
  calc
    Psi u 1 1 x ≤ Psi (fun y : ℝ => Real.exp (-k * y)) 1 1 x :=
      Psi_mono one_pos one_pos huexp x hiu hexp_int
    _ = 1 / (1 - k ^ 2) * Real.exp (-k * x) := Psi_exp hk hk1 x
/-- c**_{χ,m,α,γ} from Theorem 1.2. -/
def cStarStar (p : CMParams) : ℝ :=
  1 + |p.χ| ^ (1/6 : ℝ) + 1 / (1 + |p.χ| ^ (1/6 : ℝ))
end
end Chemotaxis.Paper1
end


