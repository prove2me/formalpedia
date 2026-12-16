-- Prove2me | Definitions.hex_4e.hex_39.Def_Chemotaxis_HigherDim_Existence_WeightedPaths
-- name    : Chemotaxis_HigherDim_Existence_WeightedPaths
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:11:51.535601+00:00
-- url     : https://prove2.me/theorems/4e394bd0-63bb-5d10-a21d-3bfe03cd2532
-- title:
--   Square-root weighted trajectories for Neumann heat flow
-- statement:
--   Let $X$ be the space of bounded continuous scalar functions on $\overline\Omega$ and $Y$ the space of bounded continuous functions on $\overline\Omega$ with values in $(\mathbb R^n)^*$. The ambient product consists of bounded continuous value paths $a$ on $[0,\tau]$ in $X$ and bounded continuous weighted derivative paths $b$ on $(0,\tau]$ in $Y$. The trajectory space inherits the product metric and is defined by the compatibility requirement
--
--   $$D_{\overline\Omega}\widetilde{a(t)}(x)=t^{-1/2}b(t)(x)\qquad(0<t\le\tau,\ x\in\overline\Omega),$$
--
--   where the tilde denotes extension by zero and the equality prescribes the Fréchet derivative within the closure. Evaluation returns $a(t)$ on $[0,\tau]$ and zero outside it. For the Neumann heat operators $H(t)$, a heat centre associated with $f\in X$ is a trajectory with $a(t)=H(t)f$ for every $t\in[0,\tau]$. A heat gradient constant is a number $C\ge0$ such that
--
--   $$\|D_{\overline\Omega}\widetilde{H(t)f}\|_\infty\le C t^{-1/2}\|f\|_\infty\qquad(0<t\le1,\ f\in X).$$
--
--   If $n>0$ and $\Omega$ is a smooth bounded domain, such a constant exists for the given heat family and is chosen before $t$ and $f$. The auxiliary facts identify a represented derivative with its within derivative on a smooth bounded domain and identify its supremum norm with the norm of the bounded continuous trace. A continuous trace gives $C^1$ regularity on the closure. Zero extension and derivative traces respect subtraction, and the $C^1$ norm of a slice difference is the sum of the value and trace difference norms. Unweighting is continuous for positive times, where multiplication by $\sqrt t$ cancels both the inverse weight in the trace norm and the heat factor $t^{-1/2}$. For $t\ge0$, positivity and preservation of constants imply preservation of any closed value band $[\delta,M]$ containing the values of $f$.
--
--   The space provides a continuous value path on $[0,\tau]$ and a continuous first spatial jet in the $C^1$ norm on $(0,\tau]$ on a smooth bounded domain. The distance between two trajectories bounds their value difference in supremum norm at every $t\in[0,\tau]$ and $\sqrt t$ times the supremum norm of its within derivative at every $t\in(0,\tau]$.
-- source:
--   Chemotaxis/HigherDim/Existence/WeightedPaths.lean, lines 20-607, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f2.hex_09.Def_Chemotaxis_HigherDim_Existence_Nonlinearity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {τ : ℝ}
/-- Bounded continuous derivative traces on the closure. -/
abbrev KDerivative (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)
/-- The Banach product containing a value path and a weighted derivative path. -/
abbrev WeightedRaw (Ω : Set (E n)) (τ : ℝ) :=
  BoundedContinuousFunction (↥(Icc (0 : ℝ) τ)) (KFun Ω) ×
    BoundedContinuousFunction (↥(Ioc (0 : ℝ) τ)) (KDerivative Ω)
/-- The derivative graph relation between the two product components. -/
def WeightedCompatible (Ω : Set (E n)) (τ : ℝ) (p : WeightedRaw Ω τ) : Prop :=
  ∀ t : ↥(Ioc (0 : ℝ) τ), ∀ x : ↥(closure Ω),
    HasFDerivWithinAt
      (ambient Ω (p.1 ⟨(t : ℝ), le_of_lt t.property.1, t.property.2⟩))
      ((Real.sqrt (t : ℝ))⁻¹ • p.2 t x) (closure Ω) x
/-- The actual weighted trajectory space, with its inherited product metric. -/
abbrev WeightedSpace (Ω : Set (E n)) (τ : ℝ) :=
  {p : WeightedRaw Ω τ // WeightedCompatible Ω τ p}
/-- Evaluate a weighted trajectory inside its closed time interval; use zero outside. -/
noncomputable def weightedEval (w : WeightedSpace Ω τ) (t : ℝ) : KFun Ω := by
  classical
  exact if ht : t ∈ Icc (0 : ℝ) τ then w.val.1 ⟨t, ht⟩ else 0
/-- Evaluation on the actual closed interval. -/
 lemma wp_eval (w : WeightedSpace Ω τ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    weightedEval w t = w.val.1 ⟨t, ht⟩ := by
  classical
  rw [weightedEval, dif_pos ht]
/-- The unweighted derivative component at a strictly positive time. -/
 def wp_trace (p : WeightedRaw Ω τ) (t : ↥(Ioc (0 : ℝ) τ)) : KDerivative Ω :=
  (Real.sqrt (t : ℝ))⁻¹ • p.2 t
/-- A graph element has the prescribed unweighted derivative on the closure. -/
 lemma wp_has (w : WeightedSpace Ω τ) (t : ↥(Ioc (0 : ℝ) τ)) :
    ∀ x : ↥(closure Ω), HasFDerivWithinAt (ambient Ω (weightedEval w t))
      (wp_trace w.val t x) (closure Ω) x := by
  intro x
  have ht : (t : ℝ) ∈ Icc 0 τ := ⟨t.property.1.le, t.property.2⟩
  rw [wp_eval w ht]
  exact w.property t x
/-- A continuous derivative trace determines the concrete within derivative. -/
 lemma wp_deriv_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : KFun Ω} {J : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x)
    (x : ↥(closure Ω)) :
    dWithin Ω (ambient Ω f) x = J x :=
  (hf x).fderivWithin (uniqueDiffOn_closure hΩ x x.property)
/-- The concrete supremum of a represented trace is its bounded-function norm. -/
 lemma wp_trace_norm {g : E n → (E n →L[ℝ] ℝ)} (J : KDerivative Ω)
    (he : ∀ x : ↥(closure Ω), g x = J x) :
    ValuesBounded Ω g ∧ supNorm Ω g = ‖J‖ := by
  have hb : ∀ r ∈ normValues Ω g, r ≤ ‖J‖ := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
    rcases Set.mem_insert_iff.mp hr with h | h
    · rw [h]
      exact norm_nonneg _
    · obtain ⟨x, hx, rfl⟩ := h
      have hx' := he ⟨x, hx⟩
      change g x = J ⟨x, hx⟩ at hx'
      rw [hx']
      exact BoundedContinuousFunction.norm_coe_le_norm J _
  have hbd : ValuesBounded Ω g := ⟨‖J‖, hb⟩
  have h0 : 0 ≤ supNorm Ω g := le_csSup hbd (Set.mem_insert 0 _)
  refine ⟨hbd, le_antisymm (csSup_le ⟨0, Set.mem_insert 0 _⟩ hb) ?_⟩
  apply (BoundedContinuousFunction.norm_le h0).2
  intro x
  rw [← he x]
  exact le_csSup hbd (Set.mem_insert_of_mem 0 ⟨x, x.property, rfl⟩)
/-- The C¹ regularity criterion for an actual continuous derivative trace. -/
 lemma wp_slice_regular (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : KFun Ω} {J : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x) :
    C1Regular Ω (ambient Ω f) := by
  have hd : DifferentiableOn ℝ (ambient Ω f) (closure Ω) := by
    intro x hx
    exact (hf ⟨x, hx⟩).differentiableWithinAt
  have hc : ContinuousOn (dWithin Ω (ambient Ω f)) (closure Ω) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : ↥(closure Ω) => dWithin Ω (ambient Ω f) x)
    have he : (fun x : ↥(closure Ω) => dWithin Ω (ambient Ω f) x) =
        fun x => J x := funext (wp_deriv_eq hΩ hf)
    rw [he]
    exact J.continuous
  apply c1Regular_of_contDiffOn hΩ
  have h := contDiffOn_succ_of_fderivWithin (n := 0) hd (by simp)
    (contDiffOn_zero.mpr hc)
  simpa using h
/-- The zero ambient representative preserves subtraction. -/
 lemma wp_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]
/-- The difference of two represented traces represents the derivative of the difference. -/
 lemma wp_sub_has {f g : KFun Ω} {J K : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x)
    (hg : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω g) (K x) (closure Ω) x) :
    ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω (f - g)) ((J - K) x) (closure Ω) x := by
  intro x
  rw [wp_ambient_sub]
  exact (hf x).sub (hg x)
/-- The exact norm of a represented within derivative. -/
 lemma wp_slice_norm (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : KFun Ω} {J : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x) :
    supNorm Ω (dWithin Ω (ambient Ω f)) = ‖J‖ :=
  (wp_trace_norm J (wp_deriv_eq hΩ hf)).2
/-- The concrete C¹ distance is the sum of the value and trace norm differences. -/
 lemma wp_c1_distance (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : KFun Ω} {J K : KDerivative Ω}
    (hf : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (J x) (closure Ω) x)
    (hg : ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω g) (K x) (closure Ω) x) :
    c1Norm Ω (ambient Ω (f - g)) = ‖f - g‖ + ‖J - K‖ := by
  unfold c1Norm
  rw [(supNorm_ambient Ω (f - g)).2, wp_slice_norm hΩ (wp_sub_has hf hg)]
/-- Positive-time unweighting is continuous in the bounded trace norm. -/
 lemma wp_trace_continuous (p : WeightedRaw Ω τ) :
    Continuous (wp_trace p) := by
  have hs : Continuous (fun t : ↥(Ioc (0 : ℝ) τ) => (Real.sqrt (t : ℝ))⁻¹) :=
    (Real.continuous_sqrt.comp continuous_subtype_val).inv₀
      (fun t => (Real.sqrt_pos.2 t.2.1).ne')
  exact hs.smul p.2.continuous
/-- At positive time the square-root factor cancels the inverse scalar in the trace norm. -/
 lemma wp_cancel_weight {t : ℝ} (ht : 0 < t) (J : KDerivative Ω) :
    Real.sqrt t * ‖(Real.sqrt t)⁻¹ • J‖ = ‖J‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt t)⁻¹),
    ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne', one_mul]
/-- The inverse square-root heat profile cancels the trajectory weight. -/
 lemma wp_sqrt_rpow {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * t ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
    mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne']
/-- Nonnegative heat operators preserving constants preserve a closed value band. -/
 lemma wp_heat_band (H : NeumannHeat Ω φ) {t δ M : ℝ} (ht : 0 ≤ t)
    {f : KFun Ω} (hf : InValueBand δ M f) :
    InValueBand δ M (H.op t f) := by
  intro x
  have hlo : ∀ y, 0 ≤ (f - δ • (1 : KFun Ω)) y := by
    intro y
    change 0 ≤ f y - δ * 1
    linarith only [(hf y).1]
  have hhi : ∀ y, 0 ≤ (M • (1 : KFun Ω) - f) y := by
    intro y
    change 0 ≤ M * 1 - f y
    linarith only [(hf y).2]
  have hl := H.spec.positive t ht _ hlo x
  have hr := H.spec.positive t ht _ hhi x
  rw [map_sub, map_smul, H.spec.constant t ht] at hl hr
  change 0 ≤ H.op t f x - δ * 1 at hl
  change 0 ≤ M * 1 - H.op t f x at hr
  exact ⟨by linarith only [hl], by linarith only [hr]⟩
/-- Weighted graph elements give continuous value paths and continuous first jets. -/
theorem weighted_regular (hΩ : IsSmoothBoundedDomain Ω φ)
    (w : WeightedSpace Ω τ) :
    ContinuousOn (weightedEval w) (Icc 0 τ) ∧
      C1TimeContinuous Ω (Ioc 0 τ) (weightedEval w) := by
  have hv0 : ContinuousOn (weightedEval w) (Icc 0 τ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun t : ↥(Icc (0 : ℝ) τ) => weightedEval w t)
    have he : (fun t : ↥(Icc (0 : ℝ) τ) => weightedEval w t) =
        fun t => w.val.1 t := funext (fun t => wp_eval w t.property)
    rw [he]
    exact w.val.1.continuous
  refine ⟨hv0, ?_, ?_⟩
  · intro t ht
    exact wp_slice_regular hΩ (wp_has w ⟨t, ht⟩)
  · intro t ht
    let t' : ↥(Ioc (0 : ℝ) τ) := ⟨t, ht⟩
    have hv : Continuous (fun s : ↥(Ioc (0 : ℝ) τ) => weightedEval w s) :=
      (hv0.mono (fun _ hs => ⟨hs.1.le, hs.2⟩)).domRestrict
    have hJ := wp_trace_continuous w.val
    apply (tendsto_nhdsWithin_iff_subtype ht _ _).mpr
    change Tendsto (fun s : ↥(Ioc (0 : ℝ) τ) =>
      c1Norm Ω (ambient Ω (weightedEval w s - weightedEval w t')))
      (𝓝 t') (𝓝 0)
    have he : (fun s : ↥(Ioc (0 : ℝ) τ) =>
        c1Norm Ω (ambient Ω (weightedEval w s - weightedEval w t'))) =
        fun s : ↥(Ioc (0 : ℝ) τ) => ‖weightedEval w s - weightedEval w t'‖ +
          ‖wp_trace w.val s - wp_trace w.val t'‖ :=
      funext fun s => wp_c1_distance hΩ (wp_has w s) (wp_has w t')
    rw [he]
    have hc : Continuous (fun s : ↥(Ioc (0 : ℝ) τ) =>
        ‖weightedEval w s - weightedEval w t'‖ +
          ‖wp_trace w.val s - wp_trace w.val t'‖) :=
      (hv.sub continuous_const).norm.add (hJ.sub continuous_const).norm
    simpa only [sub_self, norm_zero, add_zero] using hc.tendsto t'
/-- The product distance controls both differences used in the weighted fixed point. -/
theorem weighted_distance_estimates (hΩ : IsSmoothBoundedDomain Ω φ)
    (w z : WeightedSpace Ω τ) :
    (∀ t ∈ Icc 0 τ, ‖weightedEval w t - weightedEval z t‖ ≤ dist w z) ∧
    (∀ t ∈ Ioc 0 τ,
      Real.sqrt t *
        supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t))) ≤
          dist w z) := by
  constructor
  · intro t ht
    rw [wp_eval w ht, wp_eval z ht, ← dist_eq_norm]
    change dist (w.val.1 ⟨t, ht⟩) (z.val.1 ⟨t, ht⟩) ≤ dist w.val z.val
    rw [Prod.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist
      (⟨t, ht⟩ : ↥(Icc (0 : ℝ) τ))).trans
      (le_max_left _ _)
  · intro t ht
    let s : ↥(Ioc (0 : ℝ) τ) := ⟨t, ht⟩
    have he := wp_slice_norm hΩ (wp_sub_has (wp_has w s) (wp_has z s))
    change supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t))) =
      ‖wp_trace w.val s - wp_trace z.val s‖ at he
    rw [he]
    simp only [wp_trace, ← smul_sub]
    rw [wp_cancel_weight ht.1]
    change ‖w.val.2 s - z.val.2 s‖ ≤ dist w.val z.val
    rw [← dist_eq_norm, Prod.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist s).trans (le_max_right _ _)
/-- A chosen heat gradient constant, with its exact quantifier order. -/
def HeatGradientBound (H : NeumannHeat Ω φ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : KFun Ω,
    supNorm Ω (dWithin Ω (ambient Ω (H.op t f))) ≤
      C * t ^ (-(1 / 2 : ℝ)) * ‖f‖
/-- A heat gradient constant exists independently of any initial datum. -/
theorem exists_heat_gradient_constant (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) :
    ∃ C : ℝ, HeatGradientBound H C := by
  obtain ⟨C, hC, hest⟩ := heat_basic_estimates hn hΩ H
  refine ⟨C, hC.le, ?_⟩
  intro t ht f
  have hv : 0 ≤ supNorm Ω (ambient Ω (H.op t f)) := by
    rw [(supNorm_ambient Ω (H.op t f)).2]
    exact norm_nonneg _
  exact (le_add_of_nonneg_left hv).trans (hest t ht f).1
/-- The equality that specifies a heat orbit as a weighted trajectory. -/
def IsHeatCenter (H : NeumannHeat Ω φ) (f : KFun Ω)
    (c : WeightedSpace Ω τ) : Prop :=
  ∀ t ∈ Icc 0 τ, weightedEval c t = H.op t f
/-- The closed affine ball with the prescribed initial value. -/
def positiveBall (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    Set (WeightedSpace Ω τ) :=
  {w | weightedEval w 0 = f ∧ dist w c ≤ δ / 2}
/-- The metric subtype on which the nonlinear contraction acts. -/
abbrev PositiveBall (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :=
  ↥(positiveBall c f δ)
/-- N05: every ball element has the common positive band and weighted gradient budget. -/
theorem positive_ball_bounds
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {CH δ M : ℝ} (hCH : HeatGradientBound H CH)
    (hδ : 0 < δ) (hδM : δ ≤ M) (_hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    (∀ t ∈ Icc 0 τ, InValueBand (δ / 2) (2 * M) (weightedEval w.val t)) ∧
    (∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t))) ≤
        CH * M + δ / 2) := by
  have hdist : dist w.val c ≤ δ / 2 := w.property.2
  have hM : 0 ≤ M := hδ.le.trans hδM
  have hfM : ‖f‖ ≤ M := by
    apply (BoundedContinuousFunction.norm_le hM).2
    intro x
    rw [Real.norm_of_nonneg (hδ.le.trans (hf x).1)]
    exact (hf x).2
  obtain ⟨hval, hgrad⟩ := weighted_distance_estimates hΩ w.val c
  constructor
  · intro t ht x
    have hv := (hval t ht).trans hdist
    rw [hc t ht] at hv
    have hpt := (BoundedContinuousFunction.norm_coe_le_norm
      (weightedEval w.val t - H.op t f) x).trans hv
    change ‖weightedEval w.val t x - H.op t f x‖ ≤ δ / 2 at hpt
    rw [Real.norm_eq_abs, abs_le] at hpt
    have hb := wp_heat_band H ht.1 hf x
    exact ⟨by linarith only [hpt.1, hb.1],
      by linarith only [hpt.2, hb.2, hδM, hM]⟩
  · intro t ht
    let s : ↥(Ioc (0 : ℝ) τ) := ⟨t, ht⟩
    have hW := wp_slice_norm hΩ (wp_has w.val s)
    have hC := wp_slice_norm hΩ (wp_has c s)
    have hD := wp_slice_norm hΩ (wp_sub_has (wp_has w.val s) (wp_has c s))
    change supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t))) =
      ‖wp_trace w.val.val s‖ at hW
    change supNorm Ω (dWithin Ω (ambient Ω (weightedEval c t))) =
      ‖wp_trace c.val s‖ at hC
    change supNorm Ω
      (dWithin Ω (ambient Ω (weightedEval w.val t - weightedEval c t))) =
        ‖wp_trace w.val.val s - wp_trace c.val s‖ at hD
    have hdiff := (hgrad t ht).trans hdist
    rw [hD] at hdiff
    have hheat : Real.sqrt t * ‖wp_trace c.val s‖ ≤ CH * M := by
      rw [← hC, hc t ⟨ht.1.le, ht.2⟩]
      calc
        _ ≤ Real.sqrt t * (CH * t ^ (-(1 / 2 : ℝ)) * ‖f‖) :=
          mul_le_mul_of_nonneg_left (hCH.2 t ⟨ht.1, ht.2.trans hτ1⟩ f)
            (Real.sqrt_nonneg _)
        _ = CH * ‖f‖ := by
          calc
            _ = CH * (Real.sqrt t * t ^ (-(1 / 2 : ℝ))) * ‖f‖ := by ring
            _ = _ := by rw [wp_sqrt_rpow ht.1, mul_one]
        _ ≤ CH * M := mul_le_mul_of_nonneg_left hfM hCH.1
    rw [hW]
    calc
      _ ≤ Real.sqrt t * (‖wp_trace w.val.val s - wp_trace c.val s‖ +
          ‖wp_trace c.val s‖) :=
        mul_le_mul_of_nonneg_left
          (by
            calc
              ‖wp_trace w.val.val s‖ =
                  ‖(wp_trace w.val.val s - wp_trace c.val s) + wp_trace c.val s‖ := by
                rw [sub_add_cancel]
              _ ≤ _ := norm_add_le _ _) (Real.sqrt_nonneg _)
      _ = Real.sqrt t * ‖wp_trace w.val.val s - wp_trace c.val s‖ +
          Real.sqrt t * ‖wp_trace c.val s‖ := by ring
      _ ≤ CH * M + δ / 2 := by linarith only [hdiff, hheat]
end
end Chemotaxis.HigherDim.Existence
end


