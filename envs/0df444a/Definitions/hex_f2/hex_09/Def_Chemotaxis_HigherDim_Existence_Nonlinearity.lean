-- Prove2me | Definitions.hex_f2.hex_09.Def_Chemotaxis_HigherDim_Existence_Nonlinearity
-- name    : Chemotaxis_HigherDim_Existence_Nonlinearity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:55:56.405302+00:00
-- url     : https://prove2.me/theorems/f2094ac2-59b3-5303-b04a-0444f2432a74
-- title:
--   Nonlinear forcing on positive value bands
-- statement:
--   For a bounded continuous function $f$ on $\overline\Omega$, membership in a closed value band means $l\le f(x)\le r$ for every $x\in\overline\Omega$. For $\gamma>0$, the bundle defines the positive-part power and the associated signal using the Neumann heat resolvent $R_\mu$.
--   $$
--    f_+^\gamma(x)=\bigl(\max\{f(x),0\}\bigr)^\gamma,\qquad v_f=\nu R_\mu(f_+^\gamma)=R_\mu(\nu f_+^\gamma).
--   $$
--   It also introduces positive first-order spatial slices, the drift and reaction contributions, their combined forcing, its representation in the bounded continuous value space, and coefficient bounds. Auxiliary facts relate pointwise values and closure gradients to the corresponding supremum and first-order norms. For each $l>0$, each real $r$, and each real exponent $q$, the power $s^q$ is smooth at every $s\in[l,r]$. Its absolute value and those of its first two derivatives have a common uniform bound on that interval, and the power admits a uniform bound and a Lipschitz constant there. The positive-part power is bounded and continuous on the closure and agrees with the ordinary power at positive values. The signal is nonnegative for every input and has continuous first-order spatial traces on the closure when $n>0$ and $\Omega$ is a smooth bounded domain, without a differentiability assumption on $f$. If $0<\delta\le M$ and $\delta/2\le f(x)\le 2M$ for every $x\in\overline\Omega$, the supremum norm of the scaled input is at most $\nu(2M)^\gamma$.
--
--   The positive-part power defines the signal for general value-space inputs, while the positive bands provide the setting for estimates of differences and coefficient bounds for the nonlinear forcing.
-- source:
--   Chemotaxis/HigherDim/Existence/Nonlinearity.lean, lines 22-709, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a5.hex_98.Def_Chemotaxis_HigherDim_Existence_Resolvent
import Definitions.hex_9c.hex_2d.Def_Chemotaxis_HigherDim_Solution
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- Membership in a closed value band. -/
def InValueBand (l r : ℝ) (f : KFun Ω) : Prop :=
  ∀ x : ↥(closure Ω), l ≤ f x ∧ f x ≤ r
/-- A bounded continuous value has a relatively continuous zero extension. -/
 lemma nl_ambient_cont (f : KFun Ω) : ContinuousOn (ambient Ω f) (closure Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun x : ↥(closure Ω) => ambient Ω f x) = fun x => f x :=
    funext fun x => ambient_apply f x.property
  change Continuous (fun x : ↥(closure Ω) => ambient Ω f x)
  rw [he]
  exact f.continuous
/-- A uniform pointwise bound controls both finiteness and the concrete supremum. -/
 lemma nl_sup_bound {Y : Type*} [NormedAddCommGroup Y] {F : E n → Y}
    {A : ℝ} (hA : 0 ≤ A) (hF : ∀ x ∈ closure Ω, ‖F x‖ ≤ A) :
    ValuesBounded Ω F ∧ supNorm Ω F ≤ A := by
  have hb : ∀ r ∈ normValues Ω F, r ≤ A := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖F x‖} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact hA
    · obtain ⟨x, hx, rfl⟩ := he
      exact hF x hx
  exact ⟨⟨A, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩
/-- The concrete supremum bounds each pointwise norm when it is finite. -/
 lemma nl_point {Y : Type*} [NormedAddCommGroup Y] {F : E n → Y}
    (hF : ValuesBounded Ω F) {x : E n} (hx : x ∈ closure Ω) :
    ‖F x‖ ≤ supNorm Ω F :=
  le_csSup hF (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)
/-- Inserting zero makes a finite supremum nonnegative. -/
 lemma nl_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {F : E n → Y}
    (hF : ValuesBounded Ω F) : 0 ≤ supNorm Ω F :=
  le_csSup hF (Set.mem_insert 0 _)
/-- The coordinate definition of the gradient is the Riesz representative. -/
 lemma nl_grad_eq (u : Scalar n) (x : E n) :
    gradWithin Ω u x = (InnerProductSpace.toDual ℝ (E n)).symm (dWithin Ω u x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let w := (InnerProductSpace.toDual ℝ (E n)).symm (dWithin Ω u x)
  calc
    gradWithin Ω u x = ∑ i : Fin n, inner ℝ (b i) w • b i := by
      unfold gradWithin
      apply Finset.sum_congr rfl
      intro i _
      have hbi : b i = basisVector i := by
        simp only [b, basisVector, EuclideanSpace.basisFun_apply]
      have hi : inner ℝ (b i) w = dWithin Ω u x (b i) := by
        rw [real_inner_comm]
        exact InnerProductSpace.toDual_symm_apply
      rw [hi, hbi]
    _ = w := b.sum_repr' w
/-- A first-order closure gradient is relatively continuous. -/
 lemma nl_grad_cont (hΩ : IsSmoothBoundedDomain Ω φ) {u : Scalar n}
    (hu : C1Regular Ω u) : ContinuousOn (gradWithin Ω u) (closure Ω) := by
  have hd : ContinuousOn (dWithin Ω u) (closure Ω) :=
    hu.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl
  have hc := (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp_continuousOn hd
  apply hc.congr
  intro x _
  exact nl_grad_eq u x
/-- The norm of the closure gradient equals the norm of its derivative. -/
 lemma nl_grad_norm (u : Scalar n) (x : E n) :
    ‖gradWithin Ω u x‖ = ‖dWithin Ω u x‖ := by
  rw [nl_grad_eq]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.norm_map _
/-- Zero extension preserves subtraction. -/
 lemma nl_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp only [Pi.sub_apply, ambient_apply _ hx]
    rfl
  · simp [ambient, hx]
/-- Subtraction preserves first-order regularity on the closure. -/
 lemma nl_c1_sub (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) (hg : C1Regular Ω (ambient Ω g)) :
    C1Regular Ω (ambient Ω (f - g)) := by
  apply c1Regular_of_contDiffOn hΩ
  rw [nl_ambient_sub]
  exact hf.1.sub hg.1
/-- Both the value and gradient at a point are controlled by the first-jet norm. -/
 lemma nl_point_c1 {u : Scalar n} (hu : C1Regular Ω u)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖u x‖ ≤ c1Norm Ω u ∧ ‖gradWithin Ω u x‖ ≤ c1Norm Ω u := by
  unfold c1Norm
  rw [nl_grad_norm]
  exact ⟨(nl_point hu.2.1 hx).trans
      (le_add_of_nonneg_right (nl_sup_nonneg hu.2.2)),
    (nl_point hu.2.2 hx).trans (le_add_of_nonneg_left (nl_sup_nonneg hu.2.1))⟩
/-- The derivative and gradient of a difference subtract on the closure. -/
 lemma nl_grad_sub (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) (hg : C1Regular Ω (ambient Ω g))
    {x : E n} (hx : x ∈ closure Ω) :
    gradWithin Ω (ambient Ω (f - g)) x =
      gradWithin Ω (ambient Ω f) x - gradWithin Ω (ambient Ω g) x := by
  simp only [nl_grad_eq, nl_ambient_sub]
  have hd : dWithin Ω (ambient Ω f - ambient Ω g) x =
      dWithin Ω (ambient Ω f) x - dWithin Ω (ambient Ω g) x :=
    fderivWithin_sub (uniqueDiffOn_closure hΩ x hx)
      (hf.1.differentiableOn (by norm_num) x hx)
      (hg.1.differentiableOn (by norm_num) x hx)
  rw [hd]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.map_sub _ _
/-- Evaluation of a difference is controlled by its Banach norm. -/
 lemma nl_eval_sub (f g : KFun Ω) (x : ↥(closure Ω)) :
    ‖f x - g x‖ ≤ ‖f - g‖ := by
  exact BoundedContinuousFunction.norm_coe_le_norm (f - g) x
/-- Arbitrary real powers are smooth, with uniformly bounded first two derivatives,
on every closed interval bounded away from zero. -/
 lemma nl_power_data {l r : ℝ} (hl : 0 < l) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc l r,
      ContDiffAt ℝ ∞ (fun z : ℝ => z ^ q) s ∧
      |s ^ q| + |deriv (fun z : ℝ => z ^ q) s| +
        |deriv (deriv (fun z : ℝ => z ^ q)) s| ≤ C := by
  have hp (p : ℝ) : ContinuousOn (fun s : ℝ => s ^ p) (Icc l r) := by
    intro s hs
    exact (Real.continuousAt_rpow_const s p
      (Or.inl (ne_of_gt (hl.trans_le hs.1)))).continuousWithinAt
  have hc : ContinuousOn (fun s : ℝ => |s ^ q| + |q * s ^ (q - 1)| +
      |q * ((q - 1) * s ^ (q - 1 - 1))|) (Icc l r) :=
    ((hp q).abs.add (continuousOn_const.mul (hp (q - 1))).abs).add
      (continuousOn_const.mul (continuousOn_const.mul (hp (q - 1 - 1)))).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 C, le_max_left _ _, fun s hs => ⟨?_, ?_⟩⟩
  · exact Real.contDiffAt_rpow_const_of_ne (ne_of_gt (hl.trans_le hs.1))
  · have hd2 : deriv (deriv (fun z : ℝ => z ^ q)) s =
        q * ((q - 1) * s ^ (q - 1 - 1)) := by
      rw [Real.deriv_rpow_const' q]
      exact ((Real.hasDerivAt_rpow_const (p := q - 1)
        (Or.inl (ne_of_gt (hl.trans_le hs.1)))).const_mul q).deriv
    rw [hd2, Real.deriv_rpow_const]
    exact (hC (Set.mem_image_of_mem _ hs)).trans (le_max_right _ _)
/-- The same positive interval admits one bound for the power and its Lipschitz constant. -/
 lemma nl_power_lip {l r : ℝ} (hl : 0 < l) (q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s ∈ Icc l r, ‖s ^ q‖ ≤ K) ∧
      ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, ‖s ^ q - t ^ q‖ ≤ K * ‖s - t‖ := by
  obtain ⟨K, hK, h⟩ := nl_power_data (r := r) hl q
  refine ⟨K, hK, ?_, ?_⟩
  · intro s hs
    rw [Real.norm_eq_abs]
    have hb := (h s hs).2
    linarith only [hb, abs_nonneg (deriv (fun z : ℝ => z ^ q) s),
      abs_nonneg (deriv (deriv (fun z : ℝ => z ^ q)) s)]
  · intro s hs t ht
    apply (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := fun z : ℝ => z ^ q) ?_ ?_ ht hs
    · intro y hy
      exact (Real.hasDerivAt_rpow_const (p := q)
        (Or.inl (ne_of_gt (hl.trans_le hy.1)))).differentiableAt
    · intro y hy
      rw [Real.norm_eq_abs]
      have hb := (h y hy).2
      linarith only [hb, abs_nonneg (y ^ q),
        abs_nonneg (deriv (deriv (fun z : ℝ => z ^ q)) y)]
/-- The continuous positive-part power has relatively continuous values. -/
theorem positivePartPower_continuous {γ : ℝ} (hγ : 0 < γ) (f : KFun Ω) :
    ContinuousOn (fun x => (max (ambient Ω f x) 0) ^ γ) (closure Ω) := by
  have hc : ContinuousOn (fun x => max (ambient Ω f x) 0) (closure Ω) := by
    have h : ContinuousOn
        (fun x => (ambient Ω f x + |ambient Ω f x|) * (1 / 2 : ℝ))
        (closure Ω) :=
      ((nl_ambient_cont f).add (nl_ambient_cont f).abs).mul continuousOn_const
    apply h.congr
    intro x _
    change max (ambient Ω f x) 0 = (ambient Ω f x + |ambient Ω f x|) * (1 / 2)
    by_cases hx : 0 ≤ ambient Ω f x
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · have hx' : ambient Ω f x ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hx', abs_of_nonpos hx']
      ring
  exact hc.rpow_const (fun _ _ => Or.inr hγ.le)
/-- The continuous positive-part power is bounded. -/
theorem positivePartPower_bounded {γ : ℝ} (hγ : 0 < γ) (f : KFun Ω) :
    ∃ C : ℝ, ∀ x ∈ closure Ω, |(max (ambient Ω f x) 0) ^ γ| ≤ C := by
  refine ⟨‖f‖ ^ γ, fun x hx => ?_⟩
  have he : ambient Ω f x ≤ ‖f‖ := by
    rw [ambient_apply f hx]
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact BoundedContinuousFunction.norm_coe_le_norm f ⟨x, hx⟩)
  rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le he (norm_nonneg _)) hγ.le
/-- A total continuous power input, agreeing with the ordinary power for positive data. -/
noncomputable def positivePartPower (γ : ℝ) (hγ : 0 < γ) (f : KFun Ω) : KFun Ω :=
  ofAmbient Ω (fun x => (max (ambient Ω f x) 0) ^ γ)
    (positivePartPower_continuous hγ f) (positivePartPower_bounded hγ f)
/-- The signal computed from the heat resolvent. -/
noncomputable def signalValue (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) : KFun Ω :=
  P.ν • resolventValue H P.μ (positivePartPower P.γ P.γ_pos f)
/-- Evaluation of the positive-part power on the closure. -/
 lemma nl_pp_apply (γ : ℝ) (hγ : 0 < γ) (f : KFun Ω)
    (x : ↥(closure Ω)) :
    positivePartPower γ hγ f x = (max (f x) 0) ^ γ := by
  change (max (ambient Ω f x) 0) ^ γ = _
  rw [ambient_apply f x.property]
/-- The scaled signal can equally be formed by scaling the resolvent input. -/
 lemma nl_signal_eq (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) :
    signalValue H P f =
      resolventValue H P.μ (P.ν • positivePartPower P.γ P.γ_pos f) := by
  unfold signalValue
  rw [← resolventOperator_apply H P.μ_pos (positivePartPower P.γ P.γ_pos f),
    ← resolventOperator_apply H P.μ_pos (P.ν • positivePartPower P.γ P.γ_pos f), map_smul]
/-- Resolvent positivity makes the signal nonnegative for every value-space input. -/
 lemma nl_signal_nonneg (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (x : ↥(closure Ω)) : 0 ≤ signalValue H P f x := by
  rw [nl_signal_eq]
  apply (resolvent_order_bound H P.μ_pos _).2.1
  intro y
  change 0 ≤ P.ν * positivePartPower P.γ P.γ_pos f y
  rw [nl_pp_apply]
  exact mul_nonneg P.ν_pos.le (Real.rpow_nonneg (le_max_right _ _) _)
/-- Every signal has a first derivative trace, with no regularity assumption on the input. -/
 lemma nl_signal_reg (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω) :
    C1Regular Ω (ambient Ω (signalValue H P f)) := by
  obtain ⟨C, _, hC⟩ := resolvent_first_holder hn hΩ H
    (θ := 1 / 2) P.μ_pos (by norm_num) (by norm_num)
  rw [nl_signal_eq]
  exact (hC _).1.1
/-- A positive value band controls the norm of the scaled power input. -/
 lemma nl_signal_input_bound (P : Parameters) {δ M : ℝ} (hδ : 0 < δ)
    (hδM : δ ≤ M) {f : KFun Ω} (hf : InValueBand (δ / 2) (2 * M) f) :
    ‖P.ν • positivePartPower P.γ P.γ_pos f‖ ≤ P.ν * (2 * M) ^ P.γ := by
  have hM : 0 ≤ 2 * M := by linarith only [hδ, hδM]
  have hB := Real.rpow_nonneg hM P.γ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.ν_pos]
  apply mul_le_mul_of_nonneg_left _ P.ν_pos.le
  apply (BoundedContinuousFunction.norm_le hB).2
  intro x
  rw [nl_pp_apply, max_eq_left (by linarith only [hδ, (hf x).1]),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith only [hδ, (hf x).1]) _)]
  exact Real.rpow_le_rpow (by linarith only [hδ, (hf x).1]) (hf x).2 P.γ_pos.le
/-- The scaled power is uniformly Lipschitz on a positive band. -/
 lemma nl_input_lip (P : Parameters) {δ M : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f g : KFun Ω,
      InValueBand (δ / 2) (2 * M) f → InValueBand (δ / 2) (2 * M) g →
      ‖P.ν • positivePartPower P.γ P.γ_pos f -
          P.ν • positivePartPower P.γ P.γ_pos g‖ ≤ K * ‖f - g‖ := by
  obtain ⟨L, hL, _, hLip⟩ := nl_power_lip (r := 2 * M)
    (by linarith only [hδ] : 0 < δ / 2) P.γ
  refine ⟨P.ν * L, mul_nonneg P.ν_pos.le hL, ?_⟩
  intro f g hf hg
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos P.ν_pos, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ P.ν_pos.le
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hL (norm_nonneg _))).2
  intro x
  change ‖positivePartPower P.γ P.γ_pos f x -
    positivePartPower P.γ P.γ_pos g x‖ ≤ _
  rw [nl_pp_apply, nl_pp_apply,
    max_eq_left (by linarith only [hδ, (hf x).1]),
    max_eq_left (by linarith only [hδ, (hg x).1])]
  exact (hLip _ (hf x) _ (hg x)).trans
    (mul_le_mul_of_nonneg_left (nl_eval_sub f g x) hL)
/-- The expanded drift coefficient, represented using within gradients. -/
noncomputable def driftValue (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (x : E n) : E n :=
  (-P.χ * P.m * ambient Ω f x ^ (P.m - 1) *
    (1 + ambient Ω (signalValue H P f) x) ^ (-P.β)) •
      gradWithin Ω (ambient Ω (signalValue H P f)) x
/-- The expanded zeroth-order reaction coefficient. -/
noncomputable def reactionValue (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (x : E n) : ℝ :=
  -P.χ * ambient Ω f x ^ P.m *
    ((1 + ambient Ω (signalValue H P f) x) ^ (-P.β) *
      (P.μ * ambient Ω (signalValue H P f) x - P.ν * ambient Ω f x ^ P.γ) -
     P.β * (1 + ambient Ω (signalValue H P f) x) ^ (-P.β - 1) *
       ‖gradWithin Ω (ambient Ω (signalValue H P f)) x‖ ^ 2) +
    ambient Ω f x * (P.a - P.b * ambient Ω f x ^ P.α)
/-- The expanded forcing as an ambient scalar formula. -/
noncomputable def rawNonlinearForcing (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (x : E n) : ℝ :=
  inner ℝ (driftValue H P f x) (gradWithin Ω (ambient Ω f) x) +
    reactionValue H P f x
/-- The positive first-order slices on which the nonlinear equation is used. -/
def PositiveC1Slice (f : KFun Ω) : Prop :=
  C1Regular Ω (ambient Ω f) ∧ ∀ x : ↥(closure Ω), 0 < f x
/-- The concrete guard needed to represent the raw forcing in the value Banach space. -/
def ForcingRepresentable (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) : Prop :=
  ContinuousOn (rawNonlinearForcing H P f) (closure Ω) ∧
    ∃ C : ℝ, ∀ x ∈ closure Ω, |rawNonlinearForcing H P f x| ≤ C
/-- The total forcing map; the guard always holds on positive first-order slices. -/
noncomputable def nonlinearForcing (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) : KFun Ω := by
  classical
  exact if hf : ForcingRepresentable H P f then
    ofAmbient Ω (rawNonlinearForcing H P f) hf.1 hf.2 else 0
/-- Positive first-order slices satisfy the forcing representation guard. -/
theorem forcing_representable (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {f : KFun Ω} (hf : PositiveC1Slice f) :
    ForcingRepresentable H P f := by
  have hu := (nl_ambient_cont f)
  have hv := nl_ambient_cont (signalValue H P f)
  have hgu := nl_grad_cont hΩ hf.1
  have hgv := nl_grad_cont hΩ (nl_signal_reg hn hΩ H P f)
  have hpos : ∀ x ∈ closure Ω, 0 < ambient Ω f x := by
    intro x hx
    rw [ambient_apply f hx]
    exact hf.2 ⟨x, hx⟩
  have hbase : ∀ x ∈ closure Ω, 1 + ambient Ω (signalValue H P f) x ≠ 0 := by
    intro x hx
    rw [ambient_apply _ hx]
    exact ne_of_gt (by linarith only [nl_signal_nonneg H P f ⟨x, hx⟩])
  have hp (q : ℝ) : ContinuousOn (fun x => ambient Ω f x ^ q) (closure Ω) :=
    hu.rpow_const (fun x hx => Or.inl (ne_of_gt (hpos x hx)))
  have hq (q : ℝ) : ContinuousOn
      (fun x => (1 + ambient Ω (signalValue H P f) x) ^ q) (closure Ω) :=
    (continuousOn_const.add hv).rpow_const (fun x hx => Or.inl (hbase x hx))
  have hB : ContinuousOn (driftValue H P f) (closure Ω) := by
    unfold driftValue
    exact ((continuousOn_const.mul (hp (P.m - 1))).mul (hq (-P.β))).smul hgv
  have hC : ContinuousOn (reactionValue H P f) (closure Ω) := by
    unfold reactionValue
    exact ((continuousOn_const.mul (hp P.m)).mul
      (((hq (-P.β)).mul ((continuousOn_const.mul hv).sub
        (continuousOn_const.mul (hp P.γ)))).sub
        ((continuousOn_const.mul (hq (-P.β - 1))).mul (hgv.norm.pow 2)))).add
      (hu.mul (continuousOn_const.sub (continuousOn_const.mul (hp P.α))))
  have hF : ContinuousOn (rawNonlinearForcing H P f) (closure Ω) := by
    unfold rawNonlinearForcing
    exact (hB.inner hgu).add hC
  exact ⟨hF, bounded_of_continuousOn hΩ hF⟩
/-- The forcing map equals the displayed formula throughout the actual positive class. -/
theorem nonlinearForcing_apply (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {f : KFun Ω} (hf : PositiveC1Slice f) (x : ↥(closure Ω)) :
    nonlinearForcing H P f x = rawNonlinearForcing H P f x := by
  classical
  have hrep := forcing_representable hn hΩ H P hf
  unfold nonlinearForcing
  rw [dif_pos hrep]
  rfl
/-- N01: the signal is nonnegative and uniformly bounded on a positive value band. -/
theorem signal_band_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f g : KFun Ω,
      InValueBand (δ / 2) (2 * M) f →
      InValueBand (δ / 2) (2 * M) g →
      (∀ x : ↥(closure Ω), 0 ≤ signalValue H P f x ∧
        signalValue H P f x ≤ P.ν / P.μ * (2 * M) ^ P.γ) ∧
      C1Regular Ω (ambient Ω (signalValue H P f)) ∧
      c1Norm Ω (ambient Ω (signalValue H P f - signalValue H P g)) ≤
        L * ‖f - g‖ := by
  obtain ⟨K, hK, hLip⟩ := nl_input_lip (M := M) (Ω := Ω) P hδ
  obtain ⟨C, hC, hdiff⟩ := resolvent_c1_difference hn hΩ H P.μ_pos
  refine ⟨C * K, mul_nonneg hC hK, ?_⟩
  intro f g hf hg
  refine ⟨?_, nl_signal_reg hn hΩ H P f, ?_⟩
  · intro x
    refine ⟨nl_signal_nonneg H P f x, ?_⟩
    let p := P.ν • positivePartPower P.γ P.γ_pos f
    rw [nl_signal_eq]
    calc
      _ ≤ ‖resolventValue H P.μ p x‖ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self _
      _ ≤ ‖resolventValue H P.μ p‖ :=
        BoundedContinuousFunction.norm_coe_le_norm _ x
      _ ≤ ‖p‖ / P.μ := (resolvent_order_bound H P.μ_pos p).1
      _ ≤ (P.ν * (2 * M) ^ P.γ) / P.μ :=
        div_le_div_of_nonneg_right (nl_signal_input_bound P hδ hδM hf) P.μ_pos.le
      _ = _ := by ring
  · rw [nl_signal_eq H P f, nl_signal_eq H P g, mul_assoc]
    exact (hdiff _ _).trans (mul_le_mul_of_nonneg_left (hLip f g hf hg) hC)
/-- A family is controlled if its pointwise size and differences have uniform
bounds on the fixed set of inputs, with the differences measured in the value norm. -/
 def nlControlled {Y : Type*} [NormedAddCommGroup Y]
    (S : Set (KFun Ω)) (F : KFun Ω → E n → Y) : Prop :=
  ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧
    (∀ f ∈ S, ∀ x ∈ closure Ω, ‖F f x‖ ≤ A) ∧
    ∀ f ∈ S, ∀ g ∈ S, ∀ x ∈ closure Ω, ‖F f x - F g x‖ ≤ L * ‖f - g‖
/-- Constant families have zero difference. -/
 lemma nl_control_const {Y : Type*} [NormedAddCommGroup Y]
    (S : Set (KFun Ω)) (c : Y) : nlControlled S (fun _ _ => c) := by
  exact ⟨‖c‖, 0, norm_nonneg _, le_rfl, fun _ _ _ _ => le_rfl,
    fun _ _ _ _ _ _ => by simp⟩
/-- Sums preserve uniform size and difference control. -/
 lemma nl_control_add {Y : Type*} [NormedAddCommGroup Y]
    {S : Set (KFun Ω)} {F G : KFun Ω → E n → Y}
    (hF : nlControlled S F) (hG : nlControlled S G) :
    nlControlled S (fun f x => F f x + G f x) := by
  obtain ⟨A, L, hA, hL, hF, hFd⟩ := hF
  obtain ⟨B, K, hB, hK, hG, hGd⟩ := hG
  refine ⟨A + B, L + K, add_nonneg hA hB, add_nonneg hL hK, ?_, ?_⟩
  · intro f hf x hx
    exact (norm_add_le _ _).trans (add_le_add (hF f hf x hx) (hG f hf x hx))
  · intro f hf g hg x hx
    have he : F f x + G f x - (F g x + G g x) =
        (F f x - F g x) + (G f x - G g x) := by abel
    rw [he, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (hFd f hf g hg x hx) (hGd f hf g hg x hx))
/-- Differences preserve uniform size and difference control. -/
 lemma nl_control_sub {Y : Type*} [NormedAddCommGroup Y]
    {S : Set (KFun Ω)} {F G : KFun Ω → E n → Y}
    (hF : nlControlled S F) (hG : nlControlled S G) :
    nlControlled S (fun f x => F f x - G f x) := by
  obtain ⟨A, L, hA, hL, hF, hFd⟩ := hF
  obtain ⟨B, K, hB, hK, hG, hGd⟩ := hG
  refine ⟨A + B, L + K, add_nonneg hA hB, add_nonneg hL hK, ?_, ?_⟩
  · intro f hf x hx
    exact (norm_sub_le _ _).trans (add_le_add (hF f hf x hx) (hG f hf x hx))
  · intro f hf g hg x hx
    have he : F f x - G f x - (F g x - G g x) =
        (F f x - F g x) - (G f x - G g x) := by abel
    rw [he, add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (hFd f hf g hg x hx) (hGd f hf g hg x hx))
/-- The scalar-vector product estimate uses only the two sizes and differences. -/
 lemma nl_control_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set (KFun Ω)} {a : KFun Ω → E n → ℝ} {F : KFun Ω → E n → Y}
    (ha : nlControlled S a) (hF : nlControlled S F) :
    nlControlled S (fun f x => a f x • F f x) := by
  obtain ⟨A, L, hA, hL, ha, had⟩ := ha
  obtain ⟨B, K, hB, hK, hF, hFd⟩ := hF
  refine ⟨A * B, A * K + L * B, mul_nonneg hA hB,
    add_nonneg (mul_nonneg hA hK) (mul_nonneg hL hB), ?_, ?_⟩
  · intro f hf x hx
    rw [norm_smul]
    exact mul_le_mul (ha f hf x hx) (hF f hf x hx) (norm_nonneg _) hA
  · intro f hf g hg x hx
    have he : a f x • F f x - a g x • F g x =
        a f x • (F f x - F g x) + (a f x - a g x) • F g x := by
      rw [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖a f x • (F f x - F g x)‖ + ‖(a f x - a g x) • F g x‖ :=
        norm_add_le _ _
      _ = ‖a f x‖ * ‖F f x - F g x‖ + ‖a f x - a g x‖ * ‖F g x‖ := by
        rw [norm_smul, norm_smul]
      _ ≤ A * (K * ‖f - g‖) + (L * ‖f - g‖) * B :=
        add_le_add
          (mul_le_mul (ha f hf x hx) (hFd f hf g hg x hx) (norm_nonneg _) hA)
          (mul_le_mul (had f hf g hg x hx) (hF g hg x hx) (norm_nonneg _)
            (mul_nonneg hL (norm_nonneg _)))
      _ = _ := by ring
/-- Scalar products are a special case of the scalar-vector product estimate. -/
 lemma nl_control_mul {S : Set (KFun Ω)} {F G : KFun Ω → E n → ℝ}
    (hF : nlControlled S F) (hG : nlControlled S G) :
    nlControlled S (fun f x => F f x * G f x) := by
  simpa only [smul_eq_mul] using nl_control_smul hF hG
/-- Taking the vector norm preserves size and Lipschitz control. -/
 lemma nl_control_norm {Y : Type*} [NormedAddCommGroup Y]
    {S : Set (KFun Ω)} {F : KFun Ω → E n → Y} (hF : nlControlled S F) :
    nlControlled S (fun f x => ‖F f x‖) := by
  obtain ⟨A, L, hA, hL, hb, hd⟩ := hF
  refine ⟨A, L, hA, hL, ?_, ?_⟩
  · intro f hf x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hb f hf x hx
  · intro f hf g hg x hx
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (hd f hf g hg x hx)
/-- Taking any real power preserves control if the scalar base lies in a positive band. -/
 lemma nl_control_rpow {S : Set (KFun Ω)} {F : KFun Ω → E n → ℝ}
    (hF : nlControlled S F) {l r : ℝ} (hl : 0 < l)
    (hr : ∀ f ∈ S, ∀ x ∈ closure Ω, F f x ∈ Icc l r) (q : ℝ) :
    nlControlled S (fun f x => F f x ^ q) := by
  obtain ⟨A, L, hA, hL, hb, hd⟩ := hF
  obtain ⟨K, hK, hKb, hKd⟩ := nl_power_lip (r := r) hl q
  refine ⟨K, K * L, hK, mul_nonneg hK hL, ?_, ?_⟩
  · intro f hf x hx
    exact hKb _ (hr f hf x hx)
  · intro f hf g hg x hx
    rw [mul_assoc]
    exact (hKd _ (hr f hf x hx) _ (hr g hg x hx)).trans
      (mul_le_mul_of_nonneg_left (hd f hf g hg x hx) hK)
/-- The input itself is uniformly controlled on the fixed positive band. -/
 lemma nl_control_input {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    nlControlled (Ω := Ω) {f | InValueBand (δ / 2) (2 * M) f}
      (fun f x => ambient Ω f x) := by
  refine ⟨2 * M, 1, by linarith only [hδ, hδM], zero_le_one, ?_, ?_⟩
  · intro f hf x hx
    change ‖ambient Ω f x‖ ≤ 2 * M
    have hfx : 0 ≤ f ⟨x, hx⟩ := by linarith only [hδ, (hf ⟨x, hx⟩).1]
    rw [ambient_apply f hx, Real.norm_eq_abs, abs_of_nonneg hfx]
    exact (hf ⟨x, hx⟩).2
  · intro f hf g hg x hx
    change ‖ambient Ω f x - ambient Ω g x‖ ≤ 1 * ‖f - g‖
    rw [ambient_apply f hx, ambient_apply g hx, one_mul]
    exact nl_eval_sub f g ⟨x, hx⟩
/-- Uniform resolvent first-jet control gives separate value and gradient family controls. -/
 lemma nl_control_signal (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    nlControlled {f | InValueBand (δ / 2) (2 * M) f}
        (fun f x => ambient Ω (signalValue H P f) x) ∧
      nlControlled {f | InValueBand (δ / 2) (2 * M) f}
        (fun f x => gradWithin Ω (ambient Ω (signalValue H P f)) x) := by
  obtain ⟨L, hL, hdiff⟩ := signal_band_bounds hn hΩ H P hδ hδM
  obtain ⟨C, hC, hfirst⟩ := resolvent_first_holder hn hΩ H
    (θ := 1 / 2) P.μ_pos (by norm_num) (by norm_num)
  let R := C * (P.ν * (2 * M) ^ P.γ)
  have hM : 0 ≤ 2 * M := by linarith only [hδ, hδM]
  have hR : 0 ≤ R := mul_nonneg hC (mul_nonneg P.ν_pos.le (Real.rpow_nonneg hM _))
  have hb (f : KFun Ω) (hf : InValueBand (δ / 2) (2 * M) f)
      (x : E n) (hx : x ∈ closure Ω) :
      ‖ambient Ω (signalValue H P f) x‖ ≤ R ∧
        ‖gradWithin Ω (ambient Ω (signalValue H P f)) x‖ ≤ R := by
    let p := P.ν • positivePartPower P.γ P.γ_pos f
    obtain ⟨hr, _, hnorm⟩ := hfirst p
    obtain ⟨hreg, hle⟩ := c1Holder_controls_c1 hr
    have htotal : c1Norm Ω (ambient Ω (resolventValue H P.μ p)) ≤ R :=
      hle.trans (hnorm.trans (mul_le_mul_of_nonneg_left
        (nl_signal_input_bound P hδ hδM hf) hC))
    rw [nl_signal_eq]
    exact ⟨(nl_point_c1 hreg hx).1.trans htotal,
      (nl_point_c1 hreg hx).2.trans htotal⟩
  have hd (f g : KFun Ω) (hf : InValueBand (δ / 2) (2 * M) f)
      (hg : InValueBand (δ / 2) (2 * M) g) (x : E n) (hx : x ∈ closure Ω) :
      ‖ambient Ω (signalValue H P f) x - ambient Ω (signalValue H P g) x‖ ≤
        L * ‖f - g‖ ∧
      ‖gradWithin Ω (ambient Ω (signalValue H P f)) x -
        gradWithin Ω (ambient Ω (signalValue H P g)) x‖ ≤ L * ‖f - g‖ := by
    have hrf := nl_signal_reg hn hΩ H P f
    have hrg := nl_signal_reg hn hΩ H P g
    have hr := nl_c1_sub hΩ hrf hrg
    have h := nl_point_c1 hr hx
    have hle := (hdiff f g hf hg).2.2
    have hv : ambient Ω (signalValue H P f - signalValue H P g) x =
        ambient Ω (signalValue H P f) x - ambient Ω (signalValue H P g) x := by
      rw [nl_ambient_sub]
      rfl
    rw [hv, nl_grad_sub hΩ hrf hrg hx] at h
    exact ⟨h.1.trans hle, h.2.trans hle⟩
  exact ⟨⟨R, L, hR, hL, fun f hf x hx => (hb f hf x hx).1,
      fun f hf g hg x hx => (hd f g hf hg x hx).1⟩,
    ⟨R, L, hR, hL, fun f hf x hx => (hb f hf x hx).2,
      fun f hf g hg x hx => (hd f g hf hg x hx).2⟩⟩
/-- N02: the four constants controlling coefficients on one positive band. -/
structure CoefficientBounds (H : NeumannHeat Ω φ) (P : Parameters) (δ M : ℝ) where
  /-- Drift size bound. -/
  B0 : ℝ
  /-- Reaction size bound. -/
  C0 : ℝ
  /-- Drift Lipschitz constant. -/
  LB : ℝ
  /-- Reaction Lipschitz constant. -/
  LC : ℝ
  /-- All four constants are nonnegative. -/
  nonneg : 0 ≤ B0 ∧ 0 ≤ C0 ∧ 0 ≤ LB ∧ 0 ≤ LC
  /-- The coefficient value bounds use no derivatives of the input. -/
  bounds : ∀ f : KFun Ω, InValueBand (δ / 2) (2 * M) f →
    ValuesBounded Ω (driftValue H P f) ∧
    ValuesBounded Ω (reactionValue H P f) ∧
    supNorm Ω (driftValue H P f) ≤ B0 ∧
    supNorm Ω (reactionValue H P f) ≤ C0
  /-- The coefficient difference bounds use only the input value norm. -/
  differences : ∀ f g : KFun Ω,
    InValueBand (δ / 2) (2 * M) f → InValueBand (δ / 2) (2 * M) g →
    supNorm Ω (fun x => driftValue H P f x - driftValue H P g x) ≤
      LB * ‖f - g‖ ∧
    supNorm Ω (fun x => reactionValue H P f x - reactionValue H P g x) ≤
      LC * ‖f - g‖
/-- N02: finite coefficient constants exist before the initial profile is chosen. -/
theorem exists_coefficient_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    Nonempty (CoefficientBounds H P δ M) := by
  let S : Set (KFun Ω) := {f | InValueBand (δ / 2) (2 * M) f}
  let U : KFun Ω → E n → ℝ := fun f x => ambient Ω f x
  let V : KFun Ω → E n → ℝ := fun f x => ambient Ω (signalValue H P f) x
  let W : KFun Ω → E n → E n := fun f x =>
    gradWithin Ω (ambient Ω (signalValue H P f)) x
  have hU : nlControlled S U := nl_control_input hδ hδM
  obtain ⟨hV, hW⟩ := nl_control_signal hn hΩ H P hδ hδM
  change nlControlled S V at hV
  change nlControlled S W at hW
  have hUrange : ∀ f ∈ S, ∀ x ∈ closure Ω, U f x ∈ Icc (δ / 2) (2 * M) := by
    intro f hf x hx
    change ambient Ω f x ∈ Icc (δ / 2) (2 * M)
    rw [ambient_apply f hx]
    exact hf ⟨x, hx⟩
  have hUp (q : ℝ) : nlControlled S (fun f x => U f x ^ q) :=
    nl_control_rpow hU (by linarith only [hδ]) hUrange q
  obtain ⟨L, _, hsignal⟩ := signal_band_bounds hn hΩ H P hδ hδM
  let R := P.ν / P.μ * (2 * M) ^ P.γ
  have hVrange : ∀ f ∈ S, ∀ x ∈ closure Ω, 1 + V f x ∈ Icc (1 : ℝ) (1 + R) := by
    intro f hf x hx
    change 1 + ambient Ω (signalValue H P f) x ∈ Icc (1 : ℝ) (1 + R)
    rw [ambient_apply _ hx]
    obtain ⟨hlo, hhi⟩ := (hsignal f f hf hf).1 ⟨x, hx⟩
    exact ⟨by linarith only [hlo], add_le_add le_rfl hhi⟩
  have hVplus : nlControlled S (fun f x => 1 + V f x) :=
    nl_control_add (nl_control_const S (1 : ℝ)) hV
  have hVp (q : ℝ) : nlControlled S (fun f x => (1 + V f x) ^ q) :=
    nl_control_rpow hVplus zero_lt_one hVrange q
  have hWn := nl_control_norm hW
  have hWsq : nlControlled S (fun f x => ‖W f x‖ ^ 2) := by
    simpa only [pow_two] using nl_control_mul hWn hWn
  have hB : nlControlled S (driftValue H P) := by
    exact nl_control_smul
      (nl_control_mul (nl_control_mul (nl_control_const S (-P.χ * P.m))
        (hUp (P.m - 1))) (hVp (-P.β))) hW
  have hD : nlControlled S (fun f x => P.μ * V f x - P.ν * U f x ^ P.γ) :=
    nl_control_sub (nl_control_mul (nl_control_const S P.μ) hV)
      (nl_control_mul (nl_control_const S P.ν) (hUp P.γ))
  have hE : nlControlled S (fun f x => (1 + V f x) ^ (-P.β) *
      (P.μ * V f x - P.ν * U f x ^ P.γ) -
        P.β * (1 + V f x) ^ (-P.β - 1) * ‖W f x‖ ^ 2) :=
    nl_control_sub (nl_control_mul (hVp (-P.β)) hD)
      (nl_control_mul (nl_control_mul (nl_control_const S P.β)
        (hVp (-P.β - 1))) hWsq)
  have hLog : nlControlled S (fun f x => U f x * (P.a - P.b * U f x ^ P.α)) :=
    nl_control_mul hU (nl_control_sub (nl_control_const S P.a)
      (nl_control_mul (nl_control_const S P.b) (hUp P.α)))
  have hC : nlControlled S (reactionValue H P) :=
    nl_control_add (nl_control_mul (nl_control_mul (nl_control_const S (-P.χ))
      (hUp P.m)) hE) hLog
  obtain ⟨B0, LB, hB0, hLB, hb, hbd⟩ := hB
  obtain ⟨C0, LC, hC0, hLC, hc, hcd⟩ := hC
  refine ⟨⟨B0, C0, LB, LC, ⟨hB0, hC0, hLB, hLC⟩, ?_, ?_⟩⟩
  · intro f hf
    obtain ⟨hfb, hfs⟩ := nl_sup_bound (Ω := Ω) (F := driftValue H P f) hB0 (hb f hf)
    obtain ⟨hgb, hgs⟩ := nl_sup_bound (Ω := Ω) (F := reactionValue H P f) hC0 (hc f hf)
    exact ⟨hfb, hgb, hfs, hgs⟩
  · intro f g hf hg
    have hBd := nl_sup_bound (Ω := Ω)
      (F := fun x => driftValue H P f x - driftValue H P g x)
      (mul_nonneg hLB (norm_nonneg (f - g))) (hbd f hf g hg)
    have hCd := nl_sup_bound (Ω := Ω)
      (F := fun x => reactionValue H P f x - reactionValue H P g x)
      (mul_nonneg hLC (norm_nonneg (f - g))) (hcd f hf g hg)
    exact ⟨hBd.2, hCd.2⟩
end
end Chemotaxis.HigherDim.Existence
end


