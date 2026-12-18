-- Prove2me | Definitions.hex_c4.hex_31.Def_PayPersuade_PPA_SL
-- name    : PayPersuade_PPA_SL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:48:55.699895+00:00
-- url     : https://prove2.me/theorems/c431dd2e-1d69-51b1-b9e7-a126bf0d66fe
-- title:
--   Paying and Persuading: state laws, penal codes and i.i.d. facts
-- statement:
--   State laws, penal codes and i.i.d. facts for the formal proof of *Paying and Persuading*.
--
--   1. Bayes' rule averages back to the prior, and the transition operator $M$ is affine: $M(\mathbb E_L[\nu])=\mathbb E_L[M\nu]$.
--   2. The state process is exogenous: for every contract, every Bayes-plausible penal code and every Receiver strategy, the barycenter of the period-$(n+j)$ posterior (and of the period-$(n+j)$ prior) given $h_n$ equals $M^j$ applied to the prior at $h_n$.
--   3. Properties of the no-information value $U$ and of the full-information value $u^{RFI}$: measurability, the bounds $|U|,|u^{RFI}|\le\|u\|$, and $U\le u^{RFI}$.
--   4. Penal codes: under the no-information penal code the Receiver's off-path value is bounded by $U(\mu_n)$ and this bound is attained by a static best response; with i.i.d. states and the constant penal code $\underline\rho$ the bound is $u_{\underline\rho}=\mathbb E_{\underline\rho}[\max_a\mathbb E_\mu u(a,\theta)]$, also attained.
--   5. Blackwell monotonicity: if $\bar\rho$ Blackwell dominates $\rho$ then $u_\rho\le u_{\bar\rho}$ (Jensen's inequality for the convex static value).
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_8c.hex_d9.Def_PayPersuade_PPA_Defs
import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
import Definitions.hex_9d.hex_f1.Def_PayPersuade_PPA_BelB
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
namespace SL
theorem wsum_summable {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {a : ℕ → ℝ} (hb : ∀ j, |a j| ≤ M) :
    Summable fun j => δ ^ j * a j := by
  refine Summable.of_norm_bounded (g := fun j => M * δ ^ j)
    ((summable_geometric_of_lt_one h0 h1).mul_left M) (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb j) (pow_nonneg h0 _)
theorem wsum_const {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (c : ℝ) :
    (1 - δ) * ∑' j : ℕ, δ ^ j * c = c := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
  have : (1 - δ) ≠ 0 := by linarith
  field_simp
theorem wsum_le {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {a b : ℕ → ℝ} (ha : ∀ j, |a j| ≤ M)
    (hb : ∀ j, |b j| ≤ M) (hab : ∀ j, a j ≤ b j) :
    (1 - δ) * ∑' j : ℕ, δ ^ j * a j ≤ (1 - δ) * ∑' j : ℕ, δ ^ j * b j := by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hab j) (pow_nonneg h0 _))
    (wsum_summable h0 h1 ha) (wsum_summable h0 h1 hb)
theorem abs_wsum_le {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {a : ℕ → ℝ} (ha : ∀ j, |a j| ≤ M) :
    |(1 - δ) * ∑' j : ℕ, δ ^ j * a j| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  have hM : ∀ j : ℕ, |(fun _ : ℕ => M) j| ≤ M := fun j => by simp [abs_of_nonneg hM0]
  have hM' : ∀ j : ℕ, |(fun _ : ℕ => -M) j| ≤ M := fun j => by simp [abs_of_nonneg hM0]
  rw [abs_le]
  constructor
  · have := wsum_le h0 h1 hM' ha (fun j => by show -M ≤ a j; linarith [neg_abs_le (a j), ha j])
    rw [wsum_const h0 h1] at this; exact this
  · have := wsum_le h0 h1 ha hM (fun j => (le_abs_self _).trans (ha j))
    rw [wsum_const h0 h1] at this; exact this
theorem measurable_wsum {α : Type*} [MeasurableSpace α] {δ M : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {a : ℕ → α → ℝ} (ham : ∀ j, Measurable (a j)) (hb : ∀ j x, |a j x| ≤ M) :
    Measurable fun x => ∑' j : ℕ, δ ^ j * a j x := by
  refine measurable_of_tendsto_metrizable (f := fun n x => ∑ j ∈ Finset.range n, δ ^ j * a j x)
    (fun n => Finset.measurable_sum _ fun j _ => (ham j).const_mul _) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (wsum_summable h0 h1 (fun j => hb j x)).hasSum.tendsto_sum_nat
theorem integral_comp_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsSFiniteKernel κ] (μ : Measure α) [SFinite μ] {f : β → ℝ}
    (hf : Integrable f (κ ∘ₘ μ)) : ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf]
  simp
theorem lintegral_comp_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (μ : Measure α) {f : β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(κ ∘ₘ μ) = ∫⁻ x, ∫⁻ y, f y ∂κ x ∂μ :=
  Measure.lintegral_bind κ.aemeasurable hf.aemeasurable
theorem abs_int_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M := by
  have h1 : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
  have h2 : ∫ x, |f x| ∂μ ≤ ∫ _x, M ∂μ :=
    integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (integrable_const M)
      (Eventually.of_forall hM)
  simp at h2
  linarith
theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hM x)
theorem measurable_coe_apply {B : Set Θ} (hB : MeasurableSet B) :
    Measurable fun ν : Belief Θ => (ν : Measure Θ) B :=
  (Measure.measurable_coe hB).comp measurable_subtype_coe
theorem bary_apply (L : Measure (Belief Θ)) {B : Set Θ} (hB : MeasurableSet B) :
    ((beliefKernel Θ) ∘ₘ L) B = ∫⁻ ν, (ν : Measure Θ) B ∂L := by
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  rfl
theorem bary_lint (L : Measure (Belief Θ)) {f : Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, f θ ∂((beliefKernel Θ) ∘ₘ L) = ∫⁻ ν, ∫⁻ θ, f θ ∂(ν : Measure Θ) ∂L :=
  lintegral_comp_meas _ _ hf
theorem measurable_int_belief {f : Θ → ℝ} (hf : Measurable f) :
    Measurable fun ν : Belief Θ => ∫ θ, f θ ∂(ν : Measure Θ) :=
  (hf.stronglyMeasurable.integral_kernel (κ := beliefKernel Θ)).measurable
theorem bary_int (L : Measure (Belief Θ)) [IsProbabilityMeasure L] {f : Θ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ θ, |f θ| ≤ M) :
    ∫ θ, f θ ∂((beliefKernel Θ) ∘ₘ L) = ∫ ν, ∫ θ, f θ ∂(ν : Measure Θ) ∂L := by
  have : IsProbabilityMeasure ((beliefKernel Θ) ∘ₘ L) := by infer_instance
  exact integral_comp_meas _ _ (integrable_of_bdd _ hf hM)
theorem bayesMean (E : Env Θ A S) (μ : Belief Θ) :
    (beliefKernel Θ) ∘ₘ ((E.signalKernel μ).map (E.bayes μ)) = (μ : Measure Θ) := by
  have hb : Measurable (E.bayes μ) := E.bayes_measurable.comp measurable_prodMk_left
  ext B hB
  rw [bary_apply _ hB, lintegral_map (measurable_coe_apply hB) hb]
  have h1 := E.bayes_spec μ B hB univ MeasurableSet.univ
  rw [Measure.restrict_univ] at h1
  have h2 : E.signalKernel μ = E.sig ∘ₘ (μ : Measure Θ) := by
    rw [Env.signalKernel, Kernel.comp_apply]; rfl
  rw [h2, h1]
  simp [measure_univ]
theorem nextPriorBind (E : Env Θ A S) (L : Measure (Belief Θ)) [IsProbabilityMeasure L] :
    (beliefKernel Θ) ∘ₘ (L.map E.nextPrior) = E.trans ∘ₘ ((beliefKernel Θ) ∘ₘ L) := by
  ext B hB
  rw [bary_apply _ hB, lintegral_map (measurable_coe_apply hB) E.measurable_nextPrior,
    Measure.bind_apply hB (Kernel.aemeasurable _),
    bary_lint _ (E.trans.measurable_coe hB)]
  refine lintegral_congr fun ν => ?_
  show (E.trans ∘ₘ (ν : Measure Θ)) B = _
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
theorem iter_affine (E : Env Θ A S) (m : ℕ) : ∀ (L : Measure (Belief Θ)) [IsProbabilityMeasure L]
    (ν0 : Belief Θ), (beliefKernel Θ) ∘ₘ L = (ν0 : Measure Θ) →
    (beliefKernel Θ) ∘ₘ (L.map (E.nextPrior^[m])) = ((E.nextPrior^[m] ν0 : Belief Θ) : Measure Θ) := by
  induction m with
  | zero => intro L _ ν0 h; simpa using h
  | succ m ih =>
    intro L _ ν0 h
    have hm : Measurable (E.nextPrior^[m]) := E.measurable_nextPrior.iterate m
    rw [Function.iterate_succ, ← Measure.map_map hm E.measurable_nextPrior]
    have : IsProbabilityMeasure (L.map E.nextPrior) :=
      Measure.isProbabilityMeasure_map E.measurable_nextPrior.aemeasurable
    rw [ih (L.map E.nextPrior) (E.nextPrior ν0) (by rw [nextPriorBind, h]; rfl)]
    rfl
theorem iter_affine_lint (E : Env Θ A S) (L : Measure (Belief Θ)) [IsProbabilityMeasure L]
    (ν0 : Belief Θ) (h : (beliefKernel Θ) ∘ₘ L = (ν0 : Measure Θ)) (m : ℕ) {B : Set Θ}
    (hB : MeasurableSet B) :
    ∫⁻ ν, ((E.nextPrior^[m] ν : Belief Θ) : Measure Θ) B ∂L =
      ((E.nextPrior^[m] ν0 : Belief Θ) : Measure Θ) B := by
  rw [← iter_affine E m L ν0 h, bary_apply _ hB,
    lintegral_map (measurable_coe_apply hB) (E.measurable_nextPrior.iterate m)]
theorem measurable_noInfoFun (E : Env Θ A S) : Measurable fun x : Belief Θ × S =>
    E.nextPrior (E.bayes x.1 x.2) :=
  E.measurable_nextPrior.comp E.bayes_measurable
instance isMarkov_noInfoKernel (E : Env Θ A S) : IsMarkovKernel E.noInfoKernel := by
  unfold Env.noInfoKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_noInfoFun E)
instance isMarkov_kernelIter (E : Env Θ A S) (j : ℕ) :
    IsMarkovKernel (Env.kernelIter E.noInfoKernel j) := by
  induction j with
  | zero => unfold Env.kernelIter; infer_instance
  | succ j ih => unfold Env.kernelIter; infer_instance
theorem kernelIter_succ' (E : Env Θ A S) (j : ℕ) :
    Env.kernelIter E.noInfoKernel (j + 1) = Env.kernelIter E.noInfoKernel j ∘ₖ E.noInfoKernel := by
  induction j with
  | zero => simp [Env.kernelIter]
  | succ j ih =>
    calc Env.kernelIter E.noInfoKernel (j + 1 + 1)
        = E.noInfoKernel ∘ₖ Env.kernelIter E.noInfoKernel (j + 1) := rfl
      _ = E.noInfoKernel ∘ₖ (Env.kernelIter E.noInfoKernel j ∘ₖ E.noInfoKernel) := by rw [ih]
      _ = (E.noInfoKernel ∘ₖ Env.kernelIter E.noInfoKernel j) ∘ₖ E.noInfoKernel :=
          (Kernel.comp_assoc _ _ _).symm
      _ = Env.kernelIter E.noInfoKernel (j + 1) ∘ₖ E.noInfoKernel := rfl
theorem noInfoKernel_lint (E : Env Θ A S) (p : Belief Θ) {g : Belief Θ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ν, g ν ∂(E.noInfoKernel p) = ∫⁻ s, g (E.nextPrior (E.bayes p s)) ∂(E.signalKernel p) := by
  unfold Env.noInfoKernel
  rw [Kernel.lintegral_map _ (measurable_noInfoFun E) _ hg,
    Kernel.lintegral_prod _ _ _ (g := fun a : Belief Θ × S => g (E.nextPrior (E.bayes a.1 a.2)))
      (hg.comp (measurable_noInfoFun E)), Kernel.id_apply,
    lintegral_dirac]
theorem bary_noInfoKernel (E : Env Θ A S) (p : Belief Θ) :
    (beliefKernel Θ) ∘ₘ (E.noInfoKernel p) = ((E.nextPrior p : Belief Θ) : Measure Θ) := by
  ext B hB
  rw [bary_apply _ hB, noInfoKernel_lint E p (measurable_coe_apply hB)]
  have hb : Measurable (E.bayes p) := E.bayes_measurable.comp measurable_prodMk_left
  have := Measure.isProbabilityMeasure_map (μ := E.signalKernel p) hb.aemeasurable
  have h := iter_affine_lint E ((E.signalKernel p).map (E.bayes p)) p (bayesMean E p) 1 hB
  rw [lintegral_map (f := fun ν : Belief Θ => ((E.nextPrior^[1] ν : Belief Θ) : Measure Θ) B)
    ((measurable_coe_apply hB).comp (E.measurable_nextPrior.iterate 1)) hb] at h
  simpa using h
theorem bary_kernelIter (E : Env Θ A S) (j : ℕ) (μ : Belief Θ) :
    (beliefKernel Θ) ∘ₘ (Env.kernelIter E.noInfoKernel j μ) =
      ((E.nextPrior^[j] μ : Belief Θ) : Measure Θ) := by
  induction j with
  | zero =>
    rw [show Env.kernelIter E.noInfoKernel 0 = Kernel.id from rfl, Kernel.id_apply,
      Measure.dirac_bind (Kernel.measurable _)]
    rfl
  | succ j ih =>
    rw [Env.kernelIter, Kernel.comp_apply]
    have hk : (beliefKernel Θ) ∘ₖ E.noInfoKernel = E.trans ∘ₖ beliefKernel Θ := by
      ext1 p
      rw [Kernel.comp_apply, Kernel.comp_apply]
      exact bary_noInfoKernel E p
    rw [Measure.comp_assoc, hk, ← Measure.comp_assoc, ih, Function.iterate_succ_apply']
    rfl
theorem abs_int_staticValue (E : Env Θ A S) (L : Measure (Belief Θ)) [IsProbabilityMeasure L] :
    |∫ p, E.staticValue p ∂L| ≤ supNorm E.u :=
  abs_int_le L (abs_staticValue_le E)
theorem abs_int_supU (E : Env Θ A S) (ν : Belief Θ) :
    |∫ θ, supU E θ ∂(ν : Measure Θ)| ≤ supNorm E.u :=
  abs_int_le _ (abs_supU_le E)
theorem measurable_supU (E : Env Θ A S) : Measurable (supU E) := (continuous_supU E).measurable
theorem int_staticValue_le (E : Env Θ A S) (L : Measure (Belief Θ)) [IsProbabilityMeasure L] :
    ∫ p, E.staticValue p ∂L ≤ ∫ θ, supU E θ ∂((beliefKernel Θ) ∘ₘ L) := by
  rw [bary_int L (measurable_supU E) (abs_supU_le E)]
  exact integral_mono (integrable_of_bdd _ (measurable_staticValue E) (abs_staticValue_le E))
    (integrable_of_bdd _ (measurable_int_belief (measurable_supU E)) (abs_int_supU E))
    (staticValue_le_int_supU E)
theorem staticValue_le_of_bary (E : Env Θ A S) (L : Measure (Belief Θ)) [IsProbabilityMeasure L]
    (μ : Belief Θ) (h : (beliefKernel Θ) ∘ₘ L = (μ : Measure Θ)) :
    E.staticValue μ ≤ ∫ p, E.staticValue p ∂L := by
  unfold Env.staticValue
  refine ciSup_le fun a => ?_
  have hu : Measurable (E.u a) := (E.u_continuous.comp (Continuous.prodMk_right a)).measurable
  have hbd : ∀ θ, |E.u a θ| ≤ supNorm E.u := abs_u_le E a
  have : E.expU μ a = ∫ p, E.expU p a ∂L := by
    unfold Env.expU
    rw [← h, bary_int L hu hbd]
  rw [this]
  refine integral_mono (integrable_of_bdd _ ((measurable_expU E).comp
    (measurable_id.prodMk measurable_const)) (fun p => abs_expU_le E p a))
    (integrable_of_bdd _ (measurable_staticValue E) (abs_staticValue_le E)) (fun p => ?_)
  exact le_ciSup (f := fun a => E.expU p a) ⟨supNorm E.u, by
    rintro _ ⟨b, rfl⟩; exact (le_abs_self _).trans (abs_expU_le E p b)⟩ a
section LawsH
variable {E : Env Θ A S} {μ₀ : Belief Θ}
open Classical in
noncomputable def K1 (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) :
    Kernel (Hist Θ A S n) (Belief Θ × A) :=
  Kernel.piecewise (measurableSet_deviated n)
      ((pen.exper n).map fun μ => (μ, defaultAction A)) (c.stage n)
instance (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) : IsMarkovKernel (K1 c pen n) := by
  unfold K1
  have h1 : IsMarkovKernel ((pen.exper n).map fun μ => (μ, defaultAction A)) :=
    Kernel.IsMarkovKernel.map _ (measurable_id.prodMk measurable_const)
  infer_instance
theorem stepLint (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (n : ℕ)
    (h : Hist Θ A S n) {F : Rec Θ A S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F r ∂(stepKernel c pen σR n h) =
      ∫⁻ z, ∫⁻ b, ∫⁻ s, ∫⁻ ω, F (z.1, z.2, b, s, ω) ∂(volume : Measure unitInterval)
        ∂(E.signalKernel z.1) ∂(σR.act n (h, z)) ∂(K1 c pen n h) := by
  have hf : Measurable fun x : (((Belief Θ × A) × A) × S) × unitInterval =>
      ((x.1.1.1.1, x.1.1.1.2, x.1.1.2, x.1.2, x.2) : Rec Θ A S) := by fun_prop
  rw [stepKernel]
  rw [Kernel.lintegral_map _ hf _ hF]
  rw [Kernel.lintegral_prod _ _ _ (g := fun a : (((Belief Θ × A) × A) × S) × unitInterval =>
    F (a.1.1.1.1, a.1.1.1.2, a.1.1.2, a.1.2, a.2)) (hF.comp hf)]
  simp only [Kernel.const_apply]
  rw [Kernel.lintegral_compProd _ _ _ (f := fun a : ((Belief Θ × A) × A) × S =>
    ∫⁻ ω, F (a.1.1.1, a.1.1.2, a.1.2, a.2, ω) ∂(volume : Measure unitInterval)) ?m1]
  case m1 => exact (hF.comp hf).lintegral_prod_right'
  rw [Kernel.lintegral_compProd _ _ _ (f := fun a : (Belief Θ × A) × A =>
    ∫⁻ s, ∫⁻ ω, F (a.1.1, a.1.2, a.2, s, ω) ∂(volume : Measure unitInterval)
      ∂(E.signalKernel.comap (fun x : Hist Θ A S n × ((Belief Θ × A) × A) => x.2.1.1)
        (measurable_fst.comp (measurable_fst.comp measurable_snd)) (h, a))) ?m2]
  case m2 =>
    have hG : Measurable fun p : ((Belief Θ × A) × A) × S =>
        ∫⁻ ω, F (p.1.1.1, p.1.1.2, p.1.2, p.2, ω) ∂(volume : Measure unitInterval) :=
      (hF.comp hf).lintegral_prod_right'
    exact hG.lintegral_kernel_prod_right' (κ := E.signalKernel.comap
      (fun a : (Belief Θ × A) × A => a.1.1) (measurable_fst.comp measurable_fst))
  simp only [Kernel.comap_apply]
  rfl
open Classical in
noncomputable def postLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) (h : Hist Θ A S n) :
    Measure (Belief Θ) :=
  if Deviated h then pen.exper n h else c.experiment n h
theorem isProb_postLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) (h : Hist Θ A S n) :
    IsProbabilityMeasure (postLaw c pen n h) := by
  unfold postLaw
  split_ifs
  · infer_instance
  · exact isProbabilityMeasure_experiment c n h
theorem bary_postLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (hpen : PenalBP E μ₀ pen)
    (n : ℕ) (h : Hist Θ A S n) :
    (beliefKernel Θ) ∘ₘ (postLaw c pen n h) = (E.priorAt μ₀ n h : Measure Θ) := by
  unfold postLaw
  split_ifs
  · exact hpen n h
  · exact c.bayesPlausible n h
open Classical in
theorem K1_lint_fst (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) (h : Hist Θ A S n)
    {G : Belief Θ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z.1 ∂(K1 c pen n h) = ∫⁻ μ, G μ ∂(postLaw c pen n h) := by
  unfold K1 postLaw
  rw [Kernel.piecewise_apply]
  by_cases hd : Deviated h
  · have hm : h ∈ {h : Hist Θ A S n | Deviated h} := hd
    simp only [hm, if_true, hd]
    have hmm : Measurable fun μ : Belief Θ => (μ, defaultAction A) := by fun_prop
    rw [Kernel.map_apply _ hmm, lintegral_map (f := fun z : Belief Θ × A => G z.1)
      (hG.comp measurable_fst) hmm]
  · have hm : h ∉ {h : Hist Θ A S n | Deviated h} := hd
    simp only [hm, if_false, hd]
    unfold Contract.experiment
    rw [lintegral_map hG measurable_fst]
theorem step_lint_postSig (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) {F : Belief Θ × S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F (r.post, r.pubSig) ∂(stepKernel c pen σR n h) =
      ∫⁻ μ, ∫⁻ s, F (μ, s) ∂(E.signalKernel μ) ∂(postLaw c pen n h) := by
  have hF' : Measurable fun r : Rec Θ A S => F (r.post, r.pubSig) :=
    hF.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd))))
  rw [stepLint c pen σR n h hF']
  have hG : Measurable fun μ : Belief Θ => ∫⁻ s, F (μ, s) ∂(E.signalKernel μ) :=
    hF.lintegral_kernel_prod_right'
  rw [← K1_lint_fst c pen n h hG]
  refine lintegral_congr fun z => ?_
  simp only [Rec.post, Rec.pubSig, lintegral_const, measure_univ, mul_one]
theorem step_lint_post (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) {G : Belief Θ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ r, G r.post ∂(stepKernel c pen σR n h) = ∫⁻ μ, G μ ∂(postLaw c pen n h) := by
  have := step_lint_postSig c pen σR n h (F := fun p : Belief Θ × S => G p.1) (hG.comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at this
  exact this
theorem measurable_hist' (n : ℕ) : Measurable fun x : Path Θ A S => x.hist n :=
  Preorder.measurable_frestrictLe n
theorem measurable_rec' (n : ℕ) : Measurable fun x : Path Θ A S => x.rec n :=
  measurable_pi_apply (n + 1)
theorem shift (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (n : ℕ)
    (h : Hist Θ A S n) {f : Path Θ A S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(contLaw c pen σR n h) =
      ∫⁻ r, ∫⁻ x, f x ∂(contLaw c pen σR (n + 1) (h.append r)) ∂(stepKernel c pen σR n h) := by
  rw [contLaw_eq_bind]
  refine Measure.lintegral_bind ?_ hf.aemeasurable
  exact ((measurable_contLaw c pen σR (n + 1)).comp
    ((measurable_append n).comp (measurable_const.prodMk measurable_id))).aemeasurable
theorem contLaw_hist_lint (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) {G : Hist Θ A S n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (x.hist n) ∂(contLaw c pen σR n h) = G h := by
  rw [← lintegral_map hG (measurable_hist' n), contLaw_hist, lintegral_dirac' _ hG]
theorem contLaw_rec_lint (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) (h : Hist Θ A S n) {G : Rec Θ A S → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (x.rec n) ∂(contLaw c pen σR n h) = ∫⁻ r, G r ∂(stepKernel c pen σR n h) := by
  rw [shift c pen σR n h (f := fun x => G (x.rec n)) (hG.comp (measurable_rec' n))]
  refine lintegral_congr fun r => ?_
  have hl : Measurable fun g : Hist Θ A S (n + 1) => G g.last := hG.comp (measurable_pi_apply _)
  have := contLaw_hist_lint c pen σR (n + 1) (h.append r) hl
  rw [append_last] at this
  exact this
theorem iter_law (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (Φ : Rec Θ A S → Belief Θ) (hΦm : Measurable Φ)
    (hΦ : ∀ m n (h : Hist Θ A S n) (B : Set Θ), MeasurableSet B →
      ∫⁻ r, ((E.nextPrior^[m] (Φ r) : Belief Θ) : Measure Θ) B ∂(stepKernel c pen σR n h) =
        ((E.nextPrior^[m] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) B)
    (hΨ : ∀ m n (h : Hist Θ A S n) (B : Set Θ), MeasurableSet B →
      ∫⁻ r, ((E.nextPrior^[m] (E.bayes r.post r.pubSig) : Belief Θ) : Measure Θ) B
          ∂(stepKernel c pen σR n h) =
        ((E.nextPrior^[m] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) B) :
    ∀ j m n (h : Hist Θ A S n) (B : Set Θ), MeasurableSet B →
      ∫⁻ x, ((E.nextPrior^[m] (Φ (x.rec (n + j))) : Belief Θ) : Measure Θ) B
          ∂(contLaw c pen σR n h) =
        ((E.nextPrior^[m + j] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) B := by
  intro j
  induction j with
  | zero =>
    intro m n h B hB
    simp only [Nat.add_zero]
    rw [contLaw_rec_lint c pen σR n h
      (G := fun r => ((E.nextPrior^[m] (Φ r) : Belief Θ) : Measure Θ) B)
      ((measurable_coe_apply hB).comp ((E.measurable_nextPrior.iterate m).comp hΦm))]
    exact hΦ m n h B hB
  | succ j ih =>
    intro m n h B hB
    have hmeas : Measurable fun x : Path Θ A S =>
        ((E.nextPrior^[m] (Φ (x.rec (n + 1 + j))) : Belief Θ) : Measure Θ) B :=
      (measurable_coe_apply hB).comp ((E.measurable_nextPrior.iterate m).comp
        (hΦm.comp (measurable_rec' _)))
    rw [show n + (j + 1) = n + 1 + j by omega, shift c pen σR n h hmeas]
    have : ∀ r : Rec Θ A S, ∫⁻ x, ((E.nextPrior^[m] (Φ (x.rec (n + 1 + j))) : Belief Θ) :
          Measure Θ) B ∂(contLaw c pen σR (n + 1) (h.append r)) =
        ((E.nextPrior^[m + j + 1] (E.bayes r.post r.pubSig) : Belief Θ) : Measure Θ) B := by
      intro r
      rw [ih m (n + 1) (h.append r) B hB, priorAt_append, Function.iterate_succ_apply]
    rw [lintegral_congr this, hΨ (m + j + 1) n h B hB]
    rfl
theorem bayes_step (c : Contract E μ₀) (pen : PenalCode Θ A S) (hpen : PenalBP E μ₀ pen)
    (σR : RStrategy Θ A S) (m n : ℕ) (h : Hist Θ A S n) (B : Set Θ) (hB : MeasurableSet B) :
    ∫⁻ r, ((E.nextPrior^[m] (E.bayes r.post r.pubSig) : Belief Θ) : Measure Θ) B
        ∂(stepKernel c pen σR n h) =
      ((E.nextPrior^[m] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) B := by
  have hg : Measurable fun ν : Belief Θ => ((E.nextPrior^[m] ν : Belief Θ) : Measure Θ) B :=
    (measurable_coe_apply hB).comp (E.measurable_nextPrior.iterate m)
  rw [step_lint_postSig c pen σR n h (F := fun p : Belief Θ × S =>
    ((E.nextPrior^[m] (E.bayes p.1 p.2) : Belief Θ) : Measure Θ) B)
    (hg.comp E.bayes_measurable)]
  have hin : ∀ μ : Belief Θ, ∫⁻ s, ((E.nextPrior^[m] (E.bayes μ s) : Belief Θ) : Measure Θ) B
      ∂(E.signalKernel μ) = ((E.nextPrior^[m] μ : Belief Θ) : Measure Θ) B := by
    intro μ
    have hb : Measurable (E.bayes μ) := E.bayes_measurable.comp measurable_prodMk_left
    have := Measure.isProbabilityMeasure_map (μ := E.signalKernel μ) hb.aemeasurable
    rw [← iter_affine_lint E _ μ (bayesMean E μ) m hB, lintegral_map hg hb]
  rw [lintegral_congr hin]
  have := isProb_postLaw c pen n h
  exact iter_affine_lint E _ _ (bary_postLaw c pen hpen n h) m hB
theorem post_step (c : Contract E μ₀) (pen : PenalCode Θ A S) (hpen : PenalBP E μ₀ pen)
    (σR : RStrategy Θ A S) (m n : ℕ) (h : Hist Θ A S n) (B : Set Θ) (hB : MeasurableSet B) :
    ∫⁻ r, ((E.nextPrior^[m] r.post : Belief Θ) : Measure Θ) B ∂(stepKernel c pen σR n h) =
      ((E.nextPrior^[m] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) B := by
  have hg : Measurable fun ν : Belief Θ => ((E.nextPrior^[m] ν : Belief Θ) : Measure Θ) B :=
    (measurable_coe_apply hB).comp (E.measurable_nextPrior.iterate m)
  rw [step_lint_post c pen σR n h hg]
  have := isProb_postLaw c pen n h
  exact iter_affine_lint E _ _ (bary_postLaw c pen hpen n h) m hB
end LawsH
section Pen
variable {E : Env Θ A S} {μ₀ : Belief Θ}
theorem deviated_of_extends {m s : ℕ} (hs : Hist Θ A S s) (h : Hist Θ A S m) (he : Extends hs h)
    (hd : Deviated h) : Deviated hs := by
  obtain ⟨hle, heq⟩ := he
  obtain ⟨i, hi⟩ := hd
  refine ⟨⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans hle)⟩, ?_⟩
  rw [← heq] at hi
  exact hi
theorem map_eq_of_lint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) {φ : α → β} (hφ : Measurable φ)
    (h : ∀ G : β → ℝ≥0∞, Measurable G → ∫⁻ x, G (φ x) ∂μ = ∫⁻ y, G y ∂ν) : μ.map φ = ν := by
  ext T hT
  rw [Measure.map_apply hφ hT, ← lintegral_indicator_one hT, ← lintegral_indicator_one (hφ hT)]
  have := h (T.indicator 1) (measurable_one.indicator hT)
  rw [← this]
  rfl
theorem dev_zero (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    {F : Rec Θ A S → ℝ≥0∞} (hF : Measurable F)
    (hz : ∀ n (h : Hist Θ A S n), Deviated h → ∫⁻ r, F r ∂(stepKernel c pen σR n h) = 0) :
    ∀ j n (h : Hist Θ A S n), Deviated h → ∫⁻ x, F (x.rec (n + j)) ∂(contLaw c pen σR n h) = 0 := by
  intro j
  induction j with
  | zero =>
    intro n h hd
    simp only [Nat.add_zero]
    rw [contLaw_rec_lint c pen σR n h hF]
    exact hz n h hd
  | succ j ih =>
    intro n h hd
    rw [show n + (j + 1) = n + 1 + j by omega,
      shift c pen σR n h (f := fun x => F (x.rec (n + 1 + j))) (hF.comp (measurable_rec' _))]
    have : ∀ r : Rec Θ A S,
        ∫⁻ x, F (x.rec (n + 1 + j)) ∂(contLaw c pen σR (n + 1) (h.append r)) = 0 :=
      fun r => ih (n + 1) (h.append r) ((deviated_append h r).2 (Or.inl hd))
    rw [lintegral_congr this, lintegral_zero]
theorem noInfo_post_dev (c : Contract E μ₀) (σR : RStrategy Θ A S) :
    ∀ j n (h : Hist Θ A S n), Deviated h → ∀ G : Belief Θ → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (x.rec (n + j)).post ∂(contLaw c (E.noInfoPenal μ₀) σR n h) =
        ∫⁻ μ, G μ ∂(Env.kernelIter E.noInfoKernel j (E.priorAt μ₀ n h)) := by
  intro j
  induction j with
  | zero =>
    intro n h hd G hG
    simp only [Nat.add_zero]
    rw [contLaw_rec_lint c _ σR n h (G := fun r => G r.post) (hG.comp measurable_fst),
      step_lint_post c _ σR n h hG]
    unfold postLaw
    rw [if_pos hd]
    show ∫⁻ μ, G μ ∂(Kernel.deterministic (E.priorAt μ₀ n) (E.measurable_priorAt μ₀ n) h) = _
    rw [Kernel.deterministic_apply, show Env.kernelIter E.noInfoKernel 0 = Kernel.id from rfl,
      Kernel.id_apply]
  | succ j ih =>
    intro n h hd G hG
    rw [show n + (j + 1) = n + 1 + j by omega,
      shift c _ σR n h (f := fun x => G (x.rec (n + 1 + j)).post)
        (hG.comp (measurable_fst.comp (measurable_rec' _)))]
    have hI : Measurable fun ν : Belief Θ =>
        ∫⁻ μ, G μ ∂(Env.kernelIter E.noInfoKernel j ν) := hG.lintegral_kernel
    have : ∀ r : Rec Θ A S,
        ∫⁻ x, G (x.rec (n + 1 + j)).post ∂(contLaw c (E.noInfoPenal μ₀) σR (n + 1) (h.append r)) =
          (fun p : Belief Θ × S => ∫⁻ μ, G μ ∂(Env.kernelIter E.noInfoKernel j
            (E.nextPrior (E.bayes p.1 p.2)))) (r.post, r.pubSig) := by
      intro r
      rw [ih (n + 1) (h.append r) ((deviated_append h r).2 (Or.inl hd)) G hG, priorAt_append]
    rw [lintegral_congr this, step_lint_postSig c _ σR n h (F := fun p : Belief Θ × S =>
      ∫⁻ μ, G μ ∂(Env.kernelIter E.noInfoKernel j (E.nextPrior (E.bayes p.1 p.2))))
      (hI.comp (measurable_noInfoFun E))]
    unfold postLaw
    rw [if_pos hd]
    show ∫⁻ μ, _ ∂(Kernel.deterministic (E.priorAt μ₀ n) (E.measurable_priorAt μ₀ n) h) = _
    rw [Kernel.deterministic_apply, lintegral_dirac, kernelIter_succ',
      Kernel.lintegral_comp _ _ _ hG, noInfoKernel_lint E _ hI]
theorem const_post_dev (c : Contract E μ₀) (ρ : ProbabilityMeasure (Belief Θ))
    (σR : RStrategy Θ A S) :
    ∀ j n (h : Hist Θ A S n), Deviated h → ∀ G : Belief Θ → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (x.rec (n + j)).post ∂(contLaw c (constPenal ρ) σR n h) =
        ∫⁻ μ, G μ ∂(ρ : Measure (Belief Θ)) := by
  intro j
  induction j with
  | zero =>
    intro n h hd G hG
    simp only [Nat.add_zero]
    rw [contLaw_rec_lint c _ σR n h (G := fun r => G r.post) (hG.comp measurable_fst),
      step_lint_post c _ σR n h hG]
    unfold postLaw
    rw [if_pos hd]
    rfl
  | succ j ih =>
    intro n h hd G hG
    rw [show n + (j + 1) = n + 1 + j by omega,
      shift c _ σR n h (f := fun x => G (x.rec (n + 1 + j)).post)
        (hG.comp (measurable_fst.comp (measurable_rec' _)))]
    have : ∀ r : Rec Θ A S,
        ∫⁻ x, G (x.rec (n + 1 + j)).post ∂(contLaw c (constPenal ρ) σR (n + 1) (h.append r)) =
          ∫⁻ μ, G μ ∂(ρ : Measure (Belief Θ)) :=
      fun r => ih (n + 1) (h.append r) ((deviated_append h r).2 (Or.inl hd)) G hG
    rw [lintegral_congr this, lintegral_const, measure_univ, mul_one]
theorem flow_bound (c : Contract E μ₀) (n : ℕ) (x : Path Θ A S) :
    |receiverFlow c n x| ≤ supNorm E.u + E.C := by
  unfold receiverFlow
  have h1 := abs_expU_le E (x.rec n).post (x.rec n).act
  have h2 := paidTransfer_nonneg c n (x.hist n) (x.rec n)
  have h3 := paidTransfer_le c n (x.hist n) (x.rec n)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]
theorem paid_dev (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S)
    (hd : Deviated h) : paidTransfer c n h r = 0 := by
  unfold paidTransfer
  rw [if_pos (Or.inl hd)]
theorem flow_dev (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (n j : ℕ)
    (h : Hist Θ A S n) (hd : Deviated h) :
    ∀ᵐ x ∂(contLaw c pen σR n h),
      receiverFlow c (n + j) x = E.expU (x.rec (n + j)).post (x.rec (n + j)).act := by
  filter_upwards [ae_extends_contLaw c pen σR n h (n + j) (by omega)] with x hx
  unfold receiverFlow
  rw [paid_dev c _ _ _ (deviated_of_extends _ h hx hd), add_zero]
theorem int_post_eq (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (n j : ℕ)
    (h : Hist Θ A S n) (ν : Measure (Belief Θ))
    (hlaw : ∀ G : Belief Θ → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (x.rec (n + j)).post ∂(contLaw c pen σR n h) = ∫⁻ μ, G μ ∂ν)
    {g : Belief Θ → ℝ} (hg : Measurable g) :
    ∫ x, g (x.rec (n + j)).post ∂(contLaw c pen σR n h) = ∫ μ, g μ ∂ν := by
  have hφ : Measurable fun x : Path Θ A S => (x.rec (n + j)).post :=
    measurable_fst.comp (measurable_rec' _)
  rw [← map_eq_of_lint _ ν hφ hlaw, integral_map hφ.aemeasurable hg.aestronglyMeasurable]
end Pen
section Pen2
variable {E : Env Θ A S} {μ₀ : Belief Θ}
open Classical in
theorem act_dev (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (am : Belief Θ → A) (ham : Measurable am)
    (hσ : ∀ n (h : Hist Θ A S n) (z : Belief Θ × A), Deviated h →
      σR.act n (h, z) = Measure.dirac (am z.1))
    (j n : ℕ) (h : Hist Θ A S n) (hd : Deviated h) :
    ∀ᵐ x ∂(contLaw c pen σR n h), (x.rec (n + j)).act = am (x.rec (n + j)).post := by
  have hact : Measurable fun r : Rec Θ A S => r.act :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hset : MeasurableSet {r : Rec Θ A S | r.act ≠ am r.post} :=
    (measurableSet_eq_fun hact (ham.comp measurable_fst)).compl
  let F : Rec Θ A S → ℝ≥0∞ := {r : Rec Θ A S | r.act ≠ am r.post}.indicator 1
  have hF : Measurable F := measurable_one.indicator hset
  have hz : ∀ n (h : Hist Θ A S n), Deviated h → ∫⁻ r, F r ∂(stepKernel c pen σR n h) = 0 := by
    intro n h hd
    rw [stepLint c pen σR n h hF]
    have : ∀ z : Belief Θ × A, ∫⁻ b, ∫⁻ s, ∫⁻ ω, F (z.1, z.2, b, s, ω)
        ∂(volume : Measure unitInterval) ∂(E.signalKernel z.1) ∂(σR.act n (h, z)) = 0 := by
      intro z
      rw [hσ n h z hd, lintegral_dirac]
      have h0 : ∀ s ω, F (z.1, z.2, am z.1, s, ω) = 0 := by
        intro s ω
        simp [F, Rec.act, Rec.post]
      simp [h0]
    rw [lintegral_congr this, lintegral_zero]
  have := dev_zero c pen σR hF hz j n h hd
  rw [lintegral_eq_zero_iff (f := fun x : Path Θ A S => F (x.rec (n + j)))
    (hF.comp (measurable_rec' _))] at this
  filter_upwards [this] with x hx
  by_contra hne
  have : F (x.rec (n + j)) = 1 := by
    simp only [F]
    rw [Set.indicator_of_mem (show x.rec (n + j) ∈ {r : Rec Θ A S | r.act ≠ am r.post} from hne)]
    rfl
  simp [this] at hx
end Pen2
end SL
theorem bayes_mean (E : Env Θ A S) (μ : Belief Θ) :
    (beliefKernel Θ) ∘ₘ ((E.signalKernel μ).map (E.bayes μ)) = (μ : Measure Θ) :=
  SL.bayesMean E μ
theorem nextPrior_bind (E : Env Θ A S) (L : Measure (Belief Θ)) [IsProbabilityMeasure L] :
    (beliefKernel Θ) ∘ₘ (L.map E.nextPrior) = E.trans ∘ₘ ((beliefKernel Θ) ∘ₘ L) :=
  SL.nextPriorBind E L
theorem measurable_uRFI (E : Env Θ A S) : Measurable E.uRFI := by
  unfold Env.uRFI
  refine Measurable.const_mul (SL.measurable_wsum E.δ_pos.le E.δ_lt_one (M := supNorm E.u)
    (fun j => (SL.measurable_int_belief (SL.measurable_supU E)).comp
      (E.measurable_nextPrior.iterate j)) (fun j ν => SL.abs_int_supU E _)) _
theorem measurable_noInfoValue (E : Env Θ A S) : Measurable E.noInfoValue := by
  unfold Env.noInfoValue
  refine Measurable.const_mul (SL.measurable_wsum E.δ_pos.le E.δ_lt_one (M := supNorm E.u)
    (fun j => ((measurable_staticValue E).stronglyMeasurable.integral_kernel
      (κ := Env.kernelIter E.noInfoKernel j)).measurable) (fun j ν => SL.abs_int_staticValue E _)) _
theorem abs_noInfoValue_le (E : Env Θ A S) (ν : Belief Θ) : |E.noInfoValue ν| ≤ supNorm E.u :=
  SL.abs_wsum_le E.δ_pos.le E.δ_lt_one (fun j => SL.abs_int_staticValue E _)
theorem abs_uRFI_le (E : Env Θ A S) (ν : Belief Θ) : |E.uRFI ν| ≤ supNorm E.u :=
  SL.abs_wsum_le E.δ_pos.le E.δ_lt_one (fun j => SL.abs_int_supU E _)
theorem noInfoValue_le_uRFI (E : Env Θ A S) (ν : Belief Θ) : E.noInfoValue ν ≤ E.uRFI ν := by
  unfold Env.noInfoValue Env.uRFI
  refine SL.wsum_le E.δ_pos.le E.δ_lt_one (fun j => SL.abs_int_staticValue E _)
    (fun j => SL.abs_int_supU E _) (fun j => ?_)
  have := SL.int_staticValue_le E (Env.kernelIter E.noInfoKernel j ν)
  rw [SL.bary_kernelIter] at this
  exact this
theorem uRFI_eq (E : Env Θ A S) (ν : Belief Θ) :
    E.uRFI ν = (1 - E.δ) * ∑' j : ℕ, E.δ ^ j *
      ∫ θ, supU E θ ∂((E.nextPrior^[j] ν : Belief Θ) : Measure Θ) := rfl
theorem penalBP_noInfo (E : Env Θ A S) (μ₀ : Belief Θ) : PenalBP E μ₀ (E.noInfoPenal μ₀) := by
  intro n h
  show (beliefKernel Θ) ∘ₘ (Kernel.deterministic (E.priorAt μ₀ n) (E.measurable_priorAt μ₀ n) h) = _
  rw [Kernel.deterministic_apply, Measure.dirac_bind (Kernel.measurable _)]
  rfl
theorem nextPrior_iid (E : Env Θ A S) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀) (ν : Belief Θ) :
    E.nextPrior ν = μ₀ := by
  apply Subtype.ext
  show E.trans ∘ₘ (ν : Measure Θ) = μ₀
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  have : ∀ θ, E.trans θ B = (μ₀ : Measure Θ) B := fun θ => by rw [hiid]
  rw [lintegral_congr this, lintegral_const, measure_univ, mul_one]
theorem priorAt_iid (E : Env Θ A S) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀) (n : ℕ)
    (h : Hist Θ A S n) : E.priorAt μ₀ n h = μ₀ := by
  cases n with
  | zero => rfl
  | succ n => exact nextPrior_iid E μ₀ hiid _
theorem penalBP_const (E : Env Θ A S) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (ρlow : ProbabilityMeasure (Belief Θ))
    (hρ : IsBayesPlausible (ρlow : Measure (Belief Θ)) μ₀) :
    PenalBP E μ₀ (constPenal (A := A) (S := S) ρlow) := by
  intro n h
  rw [priorAt_iid E μ₀ hiid]
  exact hρ.2
theorem abs_noTransferValue_le (E : Env Θ A S) (ρ : ProbabilityMeasure (Belief Θ)) :
    |E.noTransferValue (ρ : Measure (Belief Θ))| ≤ supNorm E.u :=
  SL.abs_int_staticValue E _
theorem noTransferValue_mono (E : Env Θ A S) (ρbar ρ : Measure (Belief Θ))
    [IsProbabilityMeasure ρ] (h : BlackwellDominates ρbar ρ) :
    E.noTransferValue ρ ≤ E.noTransferValue ρbar := by
  obtain ⟨κ, hκ, hρbar, hmart⟩ := h
  unfold Env.noTransferValue
  rw [← hρbar, SL.integral_comp_meas κ ρ (SL.integrable_of_bdd _ (measurable_staticValue E)
    (abs_staticValue_le E))]
  refine integral_mono_ae (SL.integrable_of_bdd _ (measurable_staticValue E)
    (abs_staticValue_le E)) (SL.integrable_of_bdd _ ((measurable_staticValue E).stronglyMeasurable.integral_kernel
      (κ := κ)).measurable (fun μ => SL.abs_int_staticValue E _)) ?_
  filter_upwards [hmart] with μ hμ
  exact SL.staticValue_le_of_bary E (κ μ) μ hμ
section Laws
variable {E : Env Θ A S} {μ₀ : Belief Θ}
theorem stateLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (hpen : PenalBP E μ₀ pen)
    (σR : RStrategy Θ A S) (n j : ℕ) (h : Hist Θ A S n) :
    (beliefKernel Θ) ∘ₘ ((contLaw c pen σR n h).map (fun x => (x.rec (n + j)).post)) =
      ((E.nextPrior^[j] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) := by
  ext B hB
  have hpm : Measurable fun x : Path Θ A S => (x.rec (n + j)).post :=
    measurable_fst.comp (SL.measurable_rec' _)
  rw [SL.bary_apply _ hB, lintegral_map (SL.measurable_coe_apply hB) hpm]
  have := SL.iter_law c pen σR (fun r => r.post) measurable_fst
    (fun m n h B hB => SL.post_step c pen hpen σR m n h B hB)
    (fun m n h B hB => SL.bayes_step c pen hpen σR m n h B hB) j 0 n h B hB
  simpa using this
theorem priorLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (hpen : PenalBP E μ₀ pen)
    (σR : RStrategy Θ A S) (n j : ℕ) (h : Hist Θ A S n) :
    (beliefKernel Θ) ∘ₘ ((contLaw c pen σR n h).map
        (fun x => E.priorAt μ₀ (n + j) (x.hist (n + j)))) =
      ((E.nextPrior^[j] (E.priorAt μ₀ n h) : Belief Θ) : Measure Θ) := by
  ext B hB
  have hpm : Measurable fun x : Path Θ A S => E.priorAt μ₀ (n + j) (x.hist (n + j)) :=
    (E.measurable_priorAt μ₀ _).comp (SL.measurable_hist' _)
  rw [SL.bary_apply _ hB, lintegral_map (SL.measurable_coe_apply hB) hpm]
  cases j with
  | zero =>
    exact SL.contLaw_hist_lint c pen σR n h
      ((SL.measurable_coe_apply hB).comp (E.measurable_priorAt μ₀ n))
  | succ j =>
    have hx : ∀ x : Path Θ A S, E.priorAt μ₀ (n + (j + 1)) (x.hist (n + (j + 1))) =
        E.nextPrior^[1] (E.bayes (x.rec (n + j)).post (x.rec (n + j)).pubSig) := by
      intro x
      show E.priorAt μ₀ (n + j + 1) (x.hist (n + j + 1)) = _
      rw [hist_succ, priorAt_append]
      rfl
    simp_rw [hx]
    have := SL.iter_law c pen σR (fun r => E.bayes r.post r.pubSig)
      (E.bayes_measurable.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))))
      (fun m n h B hB => SL.bayes_step c pen hpen σR m n h B hB)
      (fun m n h B hB => SL.bayes_step c pen hpen σR m n h B hB) j 1 n h B hB
    rw [this, add_comm]
end Laws
theorem penalBound_noInfo (E : Env Θ A S) (μ₀ : Belief Θ) :
    PenalBound E μ₀ (E.noInfoPenal μ₀) (fun n h => E.noInfoValue (E.priorAt μ₀ n h)) := by
  intro c σR n h hd
  have hM : ∀ ν : Measure (Belief Θ), IsProbabilityMeasure ν →
      |∫ p, E.staticValue p ∂ν| ≤ supNorm E.u + E.C := fun ν _ =>
    (SL.abs_int_staticValue E ν).trans (by linarith [C_nonneg E])
  have := isProbabilityMeasure_contLaw c (E.noInfoPenal μ₀) σR n h
  refine SL.wsum_le E.δ_pos.le E.δ_lt_one
    (fun j => SL.abs_int_le _ (SL.flow_bound c (n + j)))
    (fun j => hM _ (inferInstance : IsProbabilityMeasure
      (Env.kernelIter E.noInfoKernel j (E.priorAt μ₀ n h)))) (fun j => ?_)
  rw [← SL.int_post_eq c _ σR n j h _ (SL.noInfo_post_dev c σR j n h hd)
    (measurable_staticValue E)]
  refine integral_mono_ae
    (SL.integrable_of_bdd _ (measurable_receiverFlow c _) (SL.flow_bound c (n + j)))
    (SL.integrable_of_bdd _ ((measurable_staticValue E).comp
      (measurable_fst.comp (SL.measurable_rec' _))) (fun x => (abs_staticValue_le E _).trans
        (by linarith [C_nonneg E]))) ?_
  filter_upwards [SL.flow_dev c _ σR n j h hd] with x hx
  rw [hx]
  exact expU_le_staticValue E _ _
theorem penalBound_const (E : Env Θ A S) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (ρlow : ProbabilityMeasure (Belief Θ)) :
    PenalBound E μ₀ (constPenal (A := A) (S := S) ρlow)
      (fun _ _ => E.noTransferValue (ρlow : Measure (Belief Θ))) := by
  intro c σR n h hd
  have := isProbabilityMeasure_contLaw c (constPenal ρlow) σR n h
  show _ ≤ E.noTransferValue (ρlow : Measure (Belief Θ))
  rw [← SL.wsum_const E.δ_pos.le E.δ_lt_one (E.noTransferValue (ρlow : Measure (Belief Θ)))]
  refine SL.wsum_le E.δ_pos.le E.δ_lt_one (M := supNorm E.u + E.C)
    (fun j => SL.abs_int_le _ (SL.flow_bound c (n + j)))
    (fun j => (abs_noTransferValue_le E ρlow).trans (by linarith [C_nonneg E])) (fun j => ?_)
  unfold Env.noTransferValue
  rw [← SL.int_post_eq c _ σR n j h _ (SL.const_post_dev c ρlow σR j n h hd)
    (measurable_staticValue E)]
  refine integral_mono_ae (SL.integrable_of_bdd _ (measurable_receiverFlow c _)
    (SL.flow_bound c (n + j)))
    (SL.integrable_of_bdd _ ((measurable_staticValue E).comp
      (measurable_fst.comp (SL.measurable_rec' _))) (fun x => (abs_staticValue_le E _).trans
        (by linarith [C_nonneg E]))) ?_
  filter_upwards [SL.flow_dev c _ σR n j h hd] with x hx
  rw [hx]
  exact expU_le_staticValue E _ _
theorem penalAttain_noInfo (E : Env Θ A S) (μ₀ : Belief Θ) :
    PenalAttain E μ₀ (E.noInfoPenal μ₀) (fun n h => E.noInfoValue (E.priorAt μ₀ n h)) := by
  obtain ⟨am, ham, hamax⟩ := exists_amax E
  refine ⟨am, ham, hamax, fun c σR hσ n h hd => ?_⟩
  show recValueAt c _ σR n h = E.noInfoValue (E.priorAt μ₀ n h)
  unfold recValueAt discounted Env.noInfoValue
  congr 1
  refine tsum_congr fun j => ?_
  congr 1
  rw [← SL.int_post_eq c _ σR n j h _ (SL.noInfo_post_dev c σR j n h hd)
    (measurable_staticValue E)]
  refine integral_congr_ae ?_
  filter_upwards [SL.flow_dev c _ σR n j h hd, SL.act_dev c _ σR am ham hσ j n h hd] with x h1 h2
  rw [h1, h2, hamax]
theorem penalAttain_const (E : Env Θ A S) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (ρlow : ProbabilityMeasure (Belief Θ)) :
    PenalAttain E μ₀ (constPenal (A := A) (S := S) ρlow)
      (fun _ _ => E.noTransferValue (ρlow : Measure (Belief Θ))) := by
  obtain ⟨am, ham, hamax⟩ := exists_amax E
  refine ⟨am, ham, hamax, fun c σR hσ n h hd => ?_⟩
  show recValueAt c _ σR n h = E.noTransferValue (ρlow : Measure (Belief Θ))
  rw [← SL.wsum_const E.δ_pos.le E.δ_lt_one (E.noTransferValue (ρlow : Measure (Belief Θ)))]
  unfold recValueAt discounted
  congr 1
  refine tsum_congr fun j => ?_
  congr 1
  unfold Env.noTransferValue
  rw [← SL.int_post_eq c _ σR n j h _ (SL.const_post_dev c ρlow σR j n h hd)
    (measurable_staticValue E)]
  refine integral_congr_ae ?_
  filter_upwards [SL.flow_dev c _ σR n j h hd, SL.act_dev c _ σR am ham hσ j n h hd] with x h1 h2
  rw [h1, h2, hamax]
end PPA
end PayPersuade


