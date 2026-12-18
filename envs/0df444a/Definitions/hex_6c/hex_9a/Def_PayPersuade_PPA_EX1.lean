-- Prove2me | Definitions.hex_6c.hex_9a.Def_PayPersuade_PPA_EX1
-- name    : PayPersuade_PPA_EX1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:27:04.281529+00:00
-- url     : https://prove2.me/theorems/6c9ad082-bfbf-59d8-a524-e7b4011ccd2b
-- title:
--   Paying and Persuading: existence of a solution of the recursive program (FE)
-- statement:
--   Existence of a solution of the recursive (promised-utility) program for the i.i.d. model of *Paying and Persuading* (Appendix B).
--
--   Let $\mathcal S$ be a weak-* closed set of posterior laws with maximal element $\bar\rho$ and least-informative element $\underline\rho$. Promises $w$ range over $[w_{lo},w_{hi}]=[-\|u\|,\,u_{\bar\rho}+C]$. A *choice* is a joint law $p$ of (a martingale coupling $\pi$ of an element of $\mathcal S$ with $\bar\rho$, a posterior $\mu$, a recommendation $a$, a transfer $t\in[0,C]$, a continuation promise $w'$). It is feasible at $w$ if the coupling is a.s. a martingale coupling of some $\rho\in\mathcal S$ with $\bar\rho$, the posterior is distributed according to the coupling's first marginal, the recommendation is obedient against the punishment value $(1-\delta)\max_b\mathbb E_\mu u(b,\theta)+\delta u_{\underline\rho}$, and promise keeping $w\le\mathbb E_p[(1-\delta)(\mathbb E_\mu u(a,\theta)+t)+\delta w']$ holds. The main proved result (`exists_FESol`) states that there is a bounded measurable $V$ and a measurable maximizer $p^*$ with
--   $$
--   V(w)=\max_{p\ \text{feasible at } w}\ \mathbb E_p\big[(1-\delta)(\mathbb E_\mu v(a,\theta)-k t)+\delta V(w')\big],
--   $$
--   together with an optimal initial promise $w_0$.
--
--   The proof iterates the Bellman operator on bounded upper semicontinuous functions (a $\delta$-contraction), uses compactness of the choice space and closedness of the feasible set, and selects measurable maximizers with the platform theorem `MeasurableSelection.exists_measurable_argmax_usc`.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
import Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc
import Theorems.hex_2d.hex_83.Thm_ProbabilityMeasureSpace_secondCountableTopology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 1000
set_option synthInstance.maxHeartbeats 400000
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace EX1
instance instSCProbEX1 {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] : SecondCountableTopology (ProbabilityMeasure X) :=
  ProbabilityMeasureSpace.secondCountableTopology
theorem usc_iSup_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (g : X × Y → EReal) (hg : UpperSemicontinuous g) :
    UpperSemicontinuous fun x => ⨆ y, g (x, y) := by
  intro x c hc
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have hP : ∀ y ∈ (univ : Set Y), ∀ᶠ z : X × Y in 𝓝 (x, y), g (z.1, z.2) < c' := by
    intro y _
    have := hg (x, y) c' (lt_of_le_of_lt (le_iSup (fun y => g (x, y)) y) h1)
    simpa using this
  have := isCompact_univ.eventually_forall_of_forall_eventually (P := fun a b => g (a, b) < c') hP
  filter_upwards [this] with x' hx'
  exact lt_of_le_of_lt (iSup_le fun y => (hx' y trivial).le) h2
theorem usc_of_coe {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (hf : UpperSemicontinuous fun x => (f x : EReal)) : UpperSemicontinuous f := by
  intro x y hy
  filter_upwards [hf x y (EReal.coe_lt_coe_iff.2 hy)] with x' h
  exact EReal.coe_lt_coe_iff.1 h
theorem usc_coe {X : Type*} [TopologicalSpace X] (f : X → ℝ) (hf : UpperSemicontinuous f) :
    UpperSemicontinuous fun x => (f x : EReal) :=
  continuous_coe_real_ereal.comp_upperSemicontinuous hf EReal.coe_strictMono.monotone
theorem cont_integral {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (f : X → ℝ) (hf : Continuous f) :
    Continuous fun p : ProbabilityMeasure X => ∫ x, f x ∂(p : Measure X) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
theorem integrable_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Continuous f) : Integrable f μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable μ
theorem usc_integral_aux {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (φ : X → ℝ) (hφ : UpperSemicontinuous φ)
    (M : ℝ) (hM : ∀ x, |φ x| ≤ M) :
    UpperSemicontinuous fun p : ProbabilityMeasure X => ∫ x, φ x ∂(p : Measure X) := by
  intro p₀
  have : Nonempty X := nonempty_of_isProbabilityMeasure (p₀ : Measure X)
  revert p₀
  set ψ : ℕ → X → ℝ := fun n x => ⨆ y, (φ y - (n : ℝ) * dist x y) with hψ
  have hbdd : ∀ (n : ℕ) (x : X), BddAbove (range fun y => φ y - (n : ℝ) * dist x y) := by
    intro n x; refine ⟨M, ?_⟩; rintro _ ⟨y, rfl⟩
    have := (abs_le.1 (hM y)).2
    have : 0 ≤ (n : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
    simp only; linarith
  have hge : ∀ n x, φ x ≤ ψ n x := fun n x => by
    have := le_ciSup (hbdd n x) x
    simpa [hψ] using this
  have hle : ∀ n x, ψ n x ≤ M := fun n x => ciSup_le fun y => by
    have := (abs_le.1 (hM y)).2
    have : 0 ≤ (n : ℝ) * dist x y := by positivity
    linarith
  have hlip : ∀ n x x', ψ n x ≤ ψ n x' + n * dist x x' := by
    intro n x x'
    apply ciSup_le; intro y
    have h1 := le_ciSup (hbdd n x') y
    have h2 : dist x' y ≤ dist x' x + dist x y := dist_triangle _ _ _
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 : (n : ℝ) * dist x' y ≤ n * dist x' x + n * dist x y := by nlinarith
    rw [dist_comm x' x] at h4
    show φ y - (n : ℝ) * dist x y ≤ ψ n x' + n * dist x x'
    linarith
  have hcont : ∀ n, Continuous (ψ n) := by
    intro n
    refine (LipschitzWith.of_dist_le_mul (K := (n : ℝ≥0)) fun x x' => ?_).continuous
    rw [Real.dist_eq, abs_le]
    have a := hlip n x x'; have b := hlip n x' x
    rw [dist_comm x' x] at b
    push_cast
    constructor <;> linarith
  have htend : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr, hrx⟩ := Metric.eventually_nhds_iff.1 (hφ x (φ x + ε / 2) (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / r)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hup : ψ n x ≤ φ x + ε / 2 := by
      apply ciSup_le; intro y
      by_cases hy : dist y x < r
      · have := hrx hy
        have : 0 ≤ (n : ℝ) * dist x y := by positivity
        linarith
      · replace hy := not_lt.1 hy
        have hn' : (2 * M / r) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have h5 : 2 * M < n * r := by rwa [div_lt_iff₀ hr] at hn'
        have h6 : (n : ℝ) * r ≤ n * dist x y := by
          rw [dist_comm]; exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)
        have a1 := (abs_le.1 (hM y)).2
        have a2 := (abs_le.1 (hM x)).1
        linarith
    constructor <;> linarith [hge n x]
  have hmeas : Measurable φ :=
    measurable_of_tendsto_metrizable (fun n => (hcont n).measurable) (tendsto_pi_nhds.2 htend)
  intro p y hy
  have hconv : Tendsto (fun n => ∫ x, ψ n x ∂(p : Measure X)) atTop
      (𝓝 (∫ x, φ x ∂(p : Measure X))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hcont n).aestronglyMeasurable) (integrable_const M)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ htend)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hge n x, hle n x, (abs_le.1 (hM x)).1]
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds hy)).exists
  have hc := (cont_integral (ψ n) (hcont n)).continuousAt (x := p)
  filter_upwards [hc.eventually (gt_mem_nhds hn)] with p' hp'
  refine lt_of_le_of_lt ?_ hp'
  have hi1 : Integrable φ (p' : Measure X) :=
    Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  exact integral_mono hi1 (integrable_of_cont _ _ (hcont n)) (fun x => hge n x)
theorem usc_integral {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (φ : X → ℝ) (hφ : UpperSemicontinuous φ)
    (M : ℝ) (hM : ∀ x, |φ x| ≤ M) :
    UpperSemicontinuous fun p : ProbabilityMeasure X => ∫ x, φ x ∂(p : Measure X) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact usc_integral_aux φ hφ M hM
theorem isClosed_ae_mem {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] (F : Z → Y)
    (hF : Continuous F) (K : Set Y) (hK : IsClosed K) :
    IsClosed {p : ProbabilityMeasure Z | ∀ᵐ z ∂(p : Measure Z), F z ∈ K} := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  rcases K.eq_empty_or_nonempty with rfl | hne
  · convert isClosed_empty
    ext p
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h
    have : (ae (p : Measure Z)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨z, hz⟩ := h.exists
    exact hz
  · have hc : Continuous fun z => Metric.infDist (F z) K :=
      (Metric.continuous_infDist_pt K).comp hF
    have heq : {p : ProbabilityMeasure Z | ∀ᵐ z ∂(p : Measure Z), F z ∈ K} =
        {p : ProbabilityMeasure Z | ∫ z, Metric.infDist (F z) K ∂(p : Measure Z) = 0} := by
      ext p
      simp only [mem_ofPred_eq]
      rw [integral_eq_zero_iff_of_nonneg (fun z => Metric.infDist_nonneg)
        (integrable_of_cont _ _ hc)]
      constructor
      · intro h; filter_upwards [h] with z hz; exact (hK.mem_iff_infDist_zero hne).1 hz
      · intro h; filter_upwards [h] with z hz; exact (hK.mem_iff_infDist_zero hne).2 hz
    rw [heq]
    exact isClosed_eq (cont_integral _ hc) continuous_const
section FE
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
variable (E : Env Θ A Unit) (Sx : Set (ProbabilityMeasure (Belief Θ)))
  (ρbar ρlow : ProbabilityMeasure (Belief Θ))
theorem abs_nTV_le (ρ : ProbabilityMeasure (Belief Θ)) :
    |E.noTransferValue (ρ : Measure (Belief Θ))| ≤ supNorm E.u := by
  unfold Env.noTransferValue
  have := norm_integral_le_of_norm_le_const (μ := (ρ : Measure (Belief Θ)))
    (f := E.staticValue) (C := supNorm E.u)
    (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact abs_staticValue_le E μ)
  simpa using this
theorem wlo_le_whi : wlo E ≤ whi E ρbar := by
  unfold wlo whi
  have := (abs_le.1 (abs_nTV_le E ρbar)).1
  have := C_nonneg E
  linarith
noncomputable def projw (w : ℝ) : ℝ := max (wlo E) (min w (whi E ρbar))
theorem projw_le (w : ℝ) : projw E ρbar w ≤ whi E ρbar :=
  max_le (wlo_le_whi E ρbar) (min_le_right _ _)
theorem projw_eq {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) : projw E ρbar w = w := by
  unfold projw; rw [min_eq_left hw.2, max_eq_right hw.1]
theorem projw_mono : Monotone (projw E ρbar) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)
theorem continuous_projw : Continuous (projw E ρbar) :=
  continuous_const.max (continuous_id.min continuous_const)
theorem feas_mono {w w' : ℝ} (hw : w ≤ w') {p : Choice Θ A}
    (h : FeasC E Sx ρbar ρlow w' p) : FeasC E Sx ρbar ρlow w p :=
  ⟨h.1, h.2.1, h.2.2.1, le_trans hw h.2.2.2⟩
theorem continuous_obeyPay : Continuous (obeyPay E ρbar) := by
  have h1 : Continuous fun c : ChoicePt Θ A => E.expU c.1.2.1 c.1.2.2 :=
    (continuous_expU E).comp (by fun_prop)
  unfold obeyPay tval wval
  fun_prop
noncomputable def mfst (π : Cpl Θ) : ProbabilityMeasure (Belief Θ) :=
  π.map measurable_fst.aemeasurable
noncomputable def msnd (π : Cpl Θ) : ProbabilityMeasure (Belief Θ) :=
  π.map measurable_snd.aemeasurable
theorem mfst_coe (π : Cpl Θ) :
    (mfst π : Measure (Belief Θ)) = (π : Measure (Belief Θ × Belief Θ)).map Prod.fst :=
  ProbabilityMeasure.toMeasure_map _ _
theorem msnd_coe (π : Cpl Θ) :
    (msnd π : Measure (Belief Θ)) = (π : Measure (Belief Θ × Belief Θ)).map Prod.snd :=
  ProbabilityMeasure.toMeasure_map _ _
theorem continuous_mfst : Continuous (mfst (Θ := Θ)) :=
  ProbabilityMeasure.continuous_map continuous_fst
theorem continuous_msnd : Continuous (msnd (Θ := Θ)) :=
  ProbabilityMeasure.continuous_map continuous_snd
theorem isClosed_Sx (hclosed : WeakStarClosed Sx) : IsClosed Sx := by
  apply IsSeqClosed.isClosed
  intro ρs ρ hmem hlim
  exact hclosed ρs ρ hmem (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
theorem cont_test (g : BoundedContinuousFunction (Belief Θ) ℝ)
    (f : BoundedContinuousFunction Θ ℝ) :
    Continuous fun p : Belief Θ × Belief Θ =>
      g p.1 * (∫ θ, f θ ∂(p.2 : Measure Θ) - ∫ θ, f θ ∂(p.1 : Measure Θ)) := by
  have hf := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  exact (g.continuous.comp continuous_fst).mul
    ((hf.comp continuous_snd).sub (hf.comp continuous_fst))
theorem isClosed_M (hclosed : WeakStarClosed Sx) :
    IsClosed {π : Cpl Θ | MartCpl Sx ρbar π} := by
  have heq : {π : Cpl Θ | MartCpl Sx ρbar π} = {π | mfst π ∈ Sx} ∩ ({π | msnd π = ρbar} ∩
      ⋂ (g : BoundedContinuousFunction (Belief Θ) ℝ) (f : BoundedContinuousFunction Θ ℝ),
        {π : Cpl Θ | ∫ p, g p.1 * (∫ θ, f θ ∂(p.2 : Measure Θ) - ∫ θ, f θ ∂(p.1 : Measure Θ))
          ∂(π : Measure (Belief Θ × Belief Θ)) = 0}) := by
    ext π
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, MartCpl, CouplingOf]
    constructor
    · rintro ⟨ρ, hρ, h1, h2, h3⟩
      have e1 : mfst π = ρ := ProbabilityMeasure.toMeasure_injective (by rw [mfst_coe, h1])
      have e2 : msnd π = ρbar := ProbabilityMeasure.toMeasure_injective (by rw [msnd_coe, h2])
      exact ⟨e1 ▸ hρ, e2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨mfst π, h1, (mfst_coe π).symm, ?_, h3⟩
      rw [← msnd_coe, h2]
  rw [heq]
  refine ((isClosed_Sx Sx hclosed).preimage continuous_mfst).inter
    ((isClosed_eq continuous_msnd continuous_const).inter ?_)
  exact isClosed_iInter fun g => isClosed_iInter fun f =>
    isClosed_eq (cont_integral _ (cont_test g f)) continuous_const
theorem cont_F2 (g : BoundedContinuousFunction (Cpl Θ) ℝ)
    (f : BoundedContinuousFunction (Belief Θ) ℝ) :
    Continuous fun c : ChoicePt Θ A => g c.1.1 * (f c.1.2.1 -
      ∫ μ, f μ ∂((c.1.1 : Measure (Belief Θ × Belief Θ)).map Prod.fst)) := by
  have e : (fun c : ChoicePt Θ A => g c.1.1 * (f c.1.2.1 -
      ∫ μ, f μ ∂((c.1.1 : Measure (Belief Θ × Belief Θ)).map Prod.fst))) =
      fun c => g c.1.1 * (f c.1.2.1 - ∫ μ, f μ ∂(mfst c.1.1 : Measure (Belief Θ))) := by
    funext c; rw [mfst_coe]
  rw [e]
  have hf := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  exact (g.continuous.comp (by fun_prop)).mul ((f.continuous.comp (by fun_prop)).sub
    (hf.comp (continuous_mfst.comp (by fun_prop))))
theorem cont_F3 (g : BoundedContinuousFunction (Cpl Θ × Belief Θ × A) ℝ) :
    Continuous fun c : ChoicePt Θ A => g c.1 * (obeyPay E ρbar c - (1 - E.δ) * E.staticValue c.1.2.1 -
      E.δ * E.noTransferValue (ρlow : Measure (Belief Θ))) := by
  have h1 := continuous_obeyPay E ρbar
  have h2 : Continuous fun c : ChoicePt Θ A => E.staticValue c.1.2.1 :=
    (continuous_staticValue E).comp (by fun_prop)
  exact (g.continuous.comp continuous_fst).mul ((h1.sub (continuous_const.mul h2)).sub
    continuous_const)
theorem isClosed_feas (hclosed : WeakStarClosed Sx) :
    IsClosed {q : ℝ × Choice Θ A | FeasC E Sx ρbar ρlow (projw E ρbar q.1) q.2} := by
  have h1 : IsClosed {q : ℝ × Choice Θ A |
      ∀ᵐ c ∂(q.2 : Measure (ChoicePt Θ A)), MartCpl Sx ρbar c.1.1} :=
    (isClosed_ae_mem (fun c : ChoicePt Θ A => c.1.1) (by fun_prop) _
      (isClosed_M Sx ρbar hclosed)).preimage continuous_snd
  have h2 : IsClosed {q : ℝ × Choice Θ A |
      ∀ (g : BoundedContinuousFunction (Cpl Θ) ℝ) (f : BoundedContinuousFunction (Belief Θ) ℝ),
        ∫ c, g c.1.1 * (f c.1.2.1 -
          ∫ μ, f μ ∂((c.1.1 : Measure (Belief Θ × Belief Θ)).map Prod.fst))
          ∂(q.2 : Measure (ChoicePt Θ A)) = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun f =>
      isClosed_eq ((cont_integral _ (cont_F2 g f)).comp continuous_snd) continuous_const
  have h3 : IsClosed {q : ℝ × Choice Θ A |
      ∀ g : BoundedContinuousFunction (Cpl Θ × Belief Θ × A) ℝ, (∀ x, 0 ≤ g x) →
        0 ≤ ∫ c, g c.1 * (obeyPay E ρbar c - (1 - E.δ) * E.staticValue c.1.2.1 -
          E.δ * E.noTransferValue (ρlow : Measure (Belief Θ)))
          ∂(q.2 : Measure (ChoicePt Θ A))} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((cont_integral _ (cont_F3 E ρbar ρlow g)).comp continuous_snd)
  have h4 : IsClosed {q : ℝ × Choice Θ A | projw E ρbar q.1 ≤
      ∫ c, obeyPay E ρbar c ∂(q.2 : Measure (ChoicePt Θ A))} :=
    isClosed_le ((continuous_projw E ρbar).comp continuous_fst)
      ((cont_integral _ (continuous_obeyPay E ρbar)).comp continuous_snd)
  exact h1.inter (h2.inter (h3.inter h4))
theorem measurable_diag : Measurable fun μ : Belief Θ => (μ, μ) :=
  measurable_id.prodMk measurable_id
noncomputable def diagC : Cpl Θ :=
  ρbar.map (f := fun μ : Belief Θ => (μ, μ)) measurable_diag.aemeasurable
theorem diagC_fst : ((diagC ρbar : Measure (Belief Θ × Belief Θ))).map Prod.fst =
    (ρbar : Measure (Belief Θ)) := by
  rw [diagC, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst measurable_diag]
  exact Measure.map_id
theorem diagC_snd : ((diagC ρbar : Measure (Belief Θ × Belief Θ))).map Prod.snd =
    (ρbar : Measure (Belief Θ)) := by
  rw [diagC, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_snd measurable_diag]
  exact Measure.map_id
theorem mart_diag (hbarS : ρbar ∈ Sx) : MartCpl Sx ρbar (diagC ρbar) := by
  refine ⟨ρbar, hbarS, diagC_fst ρbar, diagC_snd ρbar, fun g f => ?_⟩
  rw [diagC, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_diag.aemeasurable
      (cont_test g f).aestronglyMeasurable]
  simp
noncomputable def pt0 (am : Belief Θ → A) (μ : Belief Θ) : ChoicePt Θ A :=
  ((diagC ρbar, μ, am μ), ((1 : unitInterval), (1 : unitInterval)))
theorem measurable_pt0 {am : Belief Θ → A} (ham : Measurable am) : Measurable (pt0 ρbar am) :=
  (measurable_const.prodMk (measurable_id.prodMk ham)).prodMk measurable_const
noncomputable def p0 {am : Belief Θ → A} (ham : Measurable am) : Choice Θ A :=
  ρbar.map (measurable_pt0 ρbar ham).aemeasurable
theorem p0_coe {am : Belief Θ → A} (ham : Measurable am) :
    (p0 ρbar ham : Measure (ChoicePt Θ A)) = (ρbar : Measure (Belief Θ)).map (pt0 ρbar am) :=
  ProbabilityMeasure.toMeasure_map _ _
theorem obeyPay_pt0 {am : Belief Θ → A} (hamax : ∀ μ, E.expU μ (am μ) = E.staticValue μ)
    (μ : Belief Θ) : obeyPay E ρbar (pt0 ρbar am μ) =
      (1 - E.δ) * E.staticValue μ + ((1 - E.δ) * E.C + E.δ * whi E ρbar) := by
  simp only [obeyPay, pt0, tval, wval, hamax, Set.Icc.coe_one]
  ring
theorem p0_feas (hbarS : ρbar ∈ Sx) {am : Belief Θ → A} (ham : Measurable am)
    (hamax : ∀ μ, E.expU μ (am μ) = E.staticValue μ) (w : ℝ) (hw : w ≤ whi E ρbar) :
    FeasC E Sx ρbar ρlow w (p0 ρbar ham) := by
  have hm := measurable_pt0 ρbar ham
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ∀ᵐ c ∂(p0 ρbar ham : Measure (ChoicePt Θ A)), c.1.1 = diagC ρbar := by
      rw [p0_coe, ae_map_iff hm.aemeasurable
        (show MeasurableSet {c : ChoicePt Θ A | c.1.1 = diagC ρbar} from
          (measurableSet_singleton _).preimage (measurable_fst.comp measurable_fst))]
      exact ae_of_all _ fun μ => rfl
    filter_upwards [h] with c hc
    rw [hc]; exact mart_diag Sx ρbar hbarS
  · intro g f
    rw [p0_coe, integral_map hm.aemeasurable (cont_F2 g f).aestronglyMeasurable]
    simp only [pt0, diagC_fst]
    rw [integral_const_mul, integral_sub (f.integrable _) (integrable_const _)]
    simp
  · intro g hg
    rw [p0_coe, integral_map hm.aemeasurable (cont_F3 E ρbar ρlow g).aestronglyMeasurable]
    apply integral_nonneg
    intro μ
    refine mul_nonneg (hg _) ?_
    rw [obeyPay_pt0 E ρbar hamax]
    simp only [pt0]
    have h1 := (abs_le.1 (abs_nTV_le E ρbar)).1
    have h2 := (abs_le.1 (abs_nTV_le E ρlow)).2
    have h3 := two_supNorm_le_C E
    have h4 := C_nonneg E
    have hδ := E.δ_pos
    have hδ1 := E.δ_lt_one
    have h5 : 0 ≤ whi E ρbar - E.noTransferValue (ρlow : Measure (Belief Θ)) := by
      unfold whi; linarith
    have h6 : 0 ≤ (1 - E.δ) * E.C := mul_nonneg (by linarith) h4
    have h7 := mul_nonneg hδ.le h5
    nlinarith
  · have hint : ∫ c, obeyPay E ρbar c ∂(p0 ρbar ham : Measure (ChoicePt Θ A)) = whi E ρbar := by
      rw [p0_coe, integral_map hm.aemeasurable (continuous_obeyPay E ρbar).aestronglyMeasurable]
      simp_rw [obeyPay_pt0 E ρbar hamax]
      rw [integral_add ((integrable_of_cont _ _ (continuous_staticValue E)).const_mul _)
        (integrable_const _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      unfold whi Env.noTransferValue
      ring
    rw [hint]; exact hw
noncomputable def phi (V : ℝ → ℝ) (c : ChoicePt Θ A) : ℝ :=
  (1 - E.δ) * (E.expV c.1.2.1 c.1.2.2 - E.k * tval E c.2.1) + E.δ * V (wval E ρbar c.2.2)
theorem objC_eq (V : ℝ → ℝ) (p : Choice Θ A) :
    objC E ρbar V p = ∫ c, phi E ρbar V c ∂(p : Measure (ChoicePt Θ A)) := rfl
noncomputable def K0 : ℝ := supNorm E.v + E.k * E.C
theorem K0_nonneg : 0 ≤ K0 E :=
  add_nonneg (supNorm_nonneg' _) (mul_nonneg E.k_pos.le (C_nonneg E))
theorem abs_phi_le (V : ℝ → ℝ) (B : ℝ) (hB : ∀ w, |V w| ≤ B) (c : ChoicePt Θ A) :
    |phi E ρbar V c| ≤ (1 - E.δ) * K0 E + E.δ * B := by
  have h1 := abs_le.1 (abs_expV_le E c.1.2.1 c.1.2.2)
  have ht0 : 0 ≤ tval E c.2.1 := mul_nonneg (C_nonneg E) c.2.1.2.1
  have ht1 : tval E c.2.1 ≤ E.C := mul_le_of_le_one_right (C_nonneg E) c.2.1.2.2
  have hk := E.k_pos
  have hkt0 : 0 ≤ E.k * tval E c.2.1 := mul_nonneg hk.le ht0
  have hkt1 : E.k * tval E c.2.1 ≤ E.k * E.C := mul_le_mul_of_nonneg_left ht1 hk.le
  have hX : |E.expV c.1.2.1 c.1.2.2 - E.k * tval E c.2.1| ≤ K0 E := by
    unfold K0; rw [abs_le]; constructor <;> linarith
  have hδ := E.δ_pos
  have hδ1 := E.δ_lt_one
  unfold phi
  calc _ ≤ |(1 - E.δ) * (E.expV c.1.2.1 c.1.2.2 - E.k * tval E c.2.1)| +
        |E.δ * V (wval E ρbar c.2.2)| := abs_add_le _ _
    _ = (1 - E.δ) * |E.expV c.1.2.1 c.1.2.2 - E.k * tval E c.2.1| +
        E.δ * |V (wval E ρbar c.2.2)| := by
      rw [abs_mul, abs_mul, abs_of_pos (sub_pos.2 hδ1), abs_of_pos hδ]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hX (sub_pos.2 hδ1).le)
        (mul_le_mul_of_nonneg_left (hB _) hδ.le)
theorem usc_phi (V : ℝ → ℝ) (hV : UpperSemicontinuous V) :
    UpperSemicontinuous (phi E ρbar V) := by
  have h0 : Continuous fun c : ChoicePt Θ A => E.expV c.1.2.1 c.1.2.2 :=
    (continuous_expV E).comp (show Continuous fun c : ChoicePt Θ A => (c.1.2.1, c.1.2.2) by
      fun_prop)
  have hc : Continuous fun c : ChoicePt Θ A =>
      (1 - E.δ) * (E.expV c.1.2.1 c.1.2.2 - E.k * tval E c.2.1) := by
    unfold tval; fun_prop
  have hw : Continuous fun c : ChoicePt Θ A => wval E ρbar c.2.2 := by
    unfold wval; fun_prop
  have hv : UpperSemicontinuous fun c : ChoicePt Θ A => E.δ * V (wval E ρbar c.2.2) :=
    (continuous_const_mul E.δ).comp_upperSemicontinuous (hV.comp hw)
      (fun a b h => mul_le_mul_of_nonneg_left h E.δ_pos.le)
  exact hc.upperSemicontinuous.add hv
theorem integrable_phi (V : ℝ → ℝ) (hV : UpperSemicontinuous V) (B : ℝ)
    (hB : ∀ w, |V w| ≤ B) (p : Choice Θ A) :
    Integrable (phi E ρbar V) (p : Measure (ChoicePt Θ A)) :=
  Integrable.of_bound (usc_phi E ρbar V hV).measurable.aestronglyMeasurable _
    (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact abs_phi_le E ρbar V B hB c)
theorem usc_objC (V : ℝ → ℝ) (hV : UpperSemicontinuous V) (B : ℝ) (hB : ∀ w, |V w| ≤ B) :
    UpperSemicontinuous (objC E ρbar V) :=
  usc_integral (phi E ρbar V) (usc_phi E ρbar V hV) _ (abs_phi_le E ρbar V B hB)
theorem abs_objC_le (V : ℝ → ℝ) (B : ℝ) (hB : ∀ w, |V w| ≤ B) (p : Choice Θ A) :
    |objC E ρbar V p| ≤ (1 - E.δ) * K0 E + E.δ * B := by
  have := norm_integral_le_of_norm_le_const (μ := (p : Measure (ChoicePt Θ A)))
    (f := phi E ρbar V) (C := (1 - E.δ) * K0 E + E.δ * B)
    (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact abs_phi_le E ρbar V B hB c)
  simpa [objC_eq] using this
open Classical in
noncomputable def G (V : ℝ → ℝ) (q : ℝ × Choice Θ A) : EReal :=
  if FeasC E Sx ρbar ρlow (projw E ρbar q.1) q.2 then ((objC E ρbar V q.2 : ℝ) : EReal) else ⊥
noncomputable def Top (V : ℝ → ℝ) (w : ℝ) : ℝ :=
  (⨆ p : Choice Θ A, G E Sx ρbar ρlow V (w, p)).toReal
theorem usc_G (hclosed : WeakStarClosed Sx) (V : ℝ → ℝ) (hV : UpperSemicontinuous V)
    (B : ℝ) (hB : ∀ w, |V w| ≤ B) : UpperSemicontinuous (G E Sx ρbar ρlow V) := by
  intro q y hy
  by_cases hq : FeasC E Sx ρbar ρlow (projw E ρbar q.1) q.2
  · have hGq : G E Sx ρbar ρlow V q = ((objC E ρbar V q.2 : ℝ) : EReal) := if_pos hq
    rw [hGq] at hy
    have h1 := (usc_coe _ (usc_objC E ρbar V hV B hB)) q.2 y hy
    have h2 := (continuous_snd.tendsto q).eventually h1
    filter_upwards [h2] with q' hq'
    unfold G
    split_ifs
    · exact hq'
    · exact lt_of_le_of_lt bot_le hq'
  · have hGq : G E Sx ρbar ρlow V q = ⊥ := if_neg hq
    have h2 : ∀ᶠ q' in 𝓝 q, q' ∈ {q : ℝ × Choice Θ A |
        FeasC E Sx ρbar ρlow (projw E ρbar q.1) q.2}ᶜ :=
      (isClosed_feas E Sx ρbar ρlow hclosed).isOpen_compl.mem_nhds hq
    filter_upwards [h2] with q' hq'
    have : G E Sx ρbar ρlow V q' = ⊥ := if_neg hq'
    rw [this]; rw [hGq] at hy; exact hy
theorem top_spec (hclosed : WeakStarClosed Sx) (hbarS : ρbar ∈ Sx) (V : ℝ → ℝ)
    (hV : UpperSemicontinuous V) (B : ℝ) (hB : ∀ w, |V w| ≤ B) :
    ∃ f : ℝ → Choice Θ A, Measurable f ∧ ∀ w,
      FeasC E Sx ρbar ρlow (projw E ρbar w) (f w) ∧
      objC E ρbar V (f w) = Top E Sx ρbar ρlow V w ∧
      (∀ p, FeasC E Sx ρbar ρlow (projw E ρbar w) p → objC E ρbar V p ≤ Top E Sx ρbar ρlow V w) ∧
      (⨆ p, G E Sx ρbar ρlow V (w, p)) = ((Top E Sx ρbar ρlow V w : ℝ) : EReal) := by
  obtain ⟨am, ham, hamax⟩ := exists_amax E
  have hfeas0 : ∀ w, FeasC E Sx ρbar ρlow (projw E ρbar w) (p0 ρbar ham) := fun w =>
    p0_feas E Sx ρbar ρlow hbarS ham hamax _ (projw_le E ρbar w)
  have : Nonempty (Choice Θ A) := ⟨p0 ρbar ham⟩
  obtain ⟨f, hfm, hf⟩ := MeasurableSelection.exists_measurable_argmax_usc
    (G E Sx ρbar ρlow V) (usc_G E Sx ρbar ρlow hclosed V hV B hB)
  refine ⟨f, hfm, fun w => ?_⟩
  have hsup := hf w
  have hfw : FeasC E Sx ρbar ρlow (projw E ρbar w) (f w) := by
    by_contra hn
    have h0 : G E Sx ρbar ρlow V (w, f w) = ⊥ := if_neg hn
    have h1 : G E Sx ρbar ρlow V (w, p0 ρbar ham) ≤ ⨆ p, G E Sx ρbar ρlow V (w, p) :=
      le_iSup (fun p => G E Sx ρbar ρlow V (w, p)) _
    have h2 : G E Sx ρbar ρlow V (w, p0 ρbar ham) =
        ((objC E ρbar V (p0 ρbar ham) : ℝ) : EReal) := if_pos (hfeas0 w)
    rw [← hsup, h0, h2] at h1
    exact EReal.coe_ne_bot _ (le_bot_iff.1 h1)
  have hGf : G E Sx ρbar ρlow V (w, f w) = ((objC E ρbar V (f w) : ℝ) : EReal) := if_pos hfw
  have htop : Top E Sx ρbar ρlow V w = objC E ρbar V (f w) := by
    unfold Top; rw [← hsup, hGf]; rfl
  refine ⟨hfw, htop.symm, fun p hp => ?_, by rw [← hsup, hGf, htop]⟩
  have h1 := le_iSup (fun p => G E Sx ρbar ρlow V (w, p)) p
  rw [← hsup, hGf] at h1
  have h2 : G E Sx ρbar ρlow V (w, p) = ((objC E ρbar V p : ℝ) : EReal) := if_pos hp
  rw [h2] at h1
  rw [htop]; exact EReal.coe_le_coe_iff.1 h1
theorem top_usc (hclosed : WeakStarClosed Sx) (hbarS : ρbar ∈ Sx) (V : ℝ → ℝ)
    (hV : UpperSemicontinuous V) (B : ℝ) (hB : ∀ w, |V w| ≤ B) :
    UpperSemicontinuous (Top E Sx ρbar ρlow V) := by
  obtain ⟨f, -, hf⟩ := top_spec E Sx ρbar ρlow hclosed hbarS V hV B hB
  apply usc_of_coe
  have : (fun w => ((Top E Sx ρbar ρlow V w : ℝ) : EReal)) =
      fun w => ⨆ p, G E Sx ρbar ρlow V (w, p) := funext fun w => ((hf w).2.2.2).symm
  rw [this]
  exact usc_iSup_compact _ (usc_G E Sx ρbar ρlow hclosed V hV B hB)
theorem top_bound (hclosed : WeakStarClosed Sx) (hbarS : ρbar ∈ Sx) (V : ℝ → ℝ)
    (hV : UpperSemicontinuous V) (B : ℝ) (hB : ∀ w, |V w| ≤ B) (w : ℝ) :
    |Top E Sx ρbar ρlow V w| ≤ (1 - E.δ) * K0 E + E.δ * B := by
  obtain ⟨f, -, hf⟩ := top_spec E Sx ρbar ρlow hclosed hbarS V hV B hB
  rw [← (hf w).2.1]
  exact abs_objC_le E ρbar V B hB _
theorem top_antitone (hclosed : WeakStarClosed Sx) (hbarS : ρbar ∈ Sx) (V : ℝ → ℝ)
    (hV : UpperSemicontinuous V) (B : ℝ) (hB : ∀ w, |V w| ≤ B) {w w' : ℝ} (h : w ≤ w') :
    Top E Sx ρbar ρlow V w' ≤ Top E Sx ρbar ρlow V w := by
  obtain ⟨f, -, hf⟩ := top_spec E Sx ρbar ρlow hclosed hbarS V hV B hB
  rw [← (hf w').2.1]
  exact (hf w).2.2.1 _ (feas_mono E Sx ρbar ρlow (projw_mono E ρbar h) (hf w').1)
theorem objC_le (V V' : ℝ → ℝ) (hV : UpperSemicontinuous V) (hV' : UpperSemicontinuous V')
    (B B' : ℝ) (hB : ∀ w, |V w| ≤ B) (hB' : ∀ w, |V' w| ≤ B') (ε : ℝ)
    (hε : ∀ w, |V w - V' w| ≤ ε) (p : Choice Θ A) :
    objC E ρbar V p ≤ objC E ρbar V' p + E.δ * ε := by
  rw [objC_eq, objC_eq]
  have hi := integrable_phi E ρbar V hV B hB p
  have hi' := integrable_phi E ρbar V' hV' B' hB' p
  have e : ∫ c, (phi E ρbar V' c + E.δ * ε) ∂(p : Measure (ChoicePt Θ A)) =
      ∫ c, phi E ρbar V' c ∂(p : Measure (ChoicePt Θ A)) + E.δ * ε := by
    rw [integral_add hi' (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
  rw [← e]
  refine integral_mono hi (hi'.add (integrable_const _)) (fun c => ?_)
  have h := mul_le_mul_of_nonneg_left (abs_le.1 (hε (wval E ρbar c.2.2))).2 E.δ_pos.le
  rw [mul_sub] at h
  simp only [phi]
  linarith
theorem top_contract (hclosed : WeakStarClosed Sx) (hbarS : ρbar ∈ Sx) (V V' : ℝ → ℝ)
    (hV : UpperSemicontinuous V) (hV' : UpperSemicontinuous V')
    (B B' : ℝ) (hB : ∀ w, |V w| ≤ B) (hB' : ∀ w, |V' w| ≤ B') (ε : ℝ)
    (hε : ∀ w, |V w - V' w| ≤ ε) (w : ℝ) :
    |Top E Sx ρbar ρlow V w - Top E Sx ρbar ρlow V' w| ≤ E.δ * ε := by
  obtain ⟨f, -, hf⟩ := top_spec E Sx ρbar ρlow hclosed hbarS V hV B hB
  obtain ⟨f', -, hf'⟩ := top_spec E Sx ρbar ρlow hclosed hbarS V' hV' B' hB'
  have hε' : ∀ w, |V' w - V w| ≤ ε := fun w => by rw [abs_sub_comm]; exact hε w
  have a : Top E Sx ρbar ρlow V w ≤ Top E Sx ρbar ρlow V' w + E.δ * ε := by
    rw [← (hf w).2.1]
    have := objC_le E ρbar V V' hV hV' B B' hB hB' ε hε (f w)
    have := (hf' w).2.2.1 _ (hf w).1
    linarith
  have b : Top E Sx ρbar ρlow V' w ≤ Top E Sx ρbar ρlow V w + E.δ * ε := by
    rw [← (hf' w).2.1]
    have := objC_le E ρbar V' V hV' hV B' B hB' hB ε hε' (f' w)
    have := (hf w).2.2.1 _ (hf' w).1
    linarith
  rw [abs_sub_le_iff]; constructor <;> linarith
noncomputable def Vs : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n + 1 => Top E Sx ρbar ρlow (Vs n)
theorem Vs_succ (n : ℕ) : Vs E Sx ρbar ρlow (n + 1) = Top E Sx ρbar ρlow (Vs E Sx ρbar ρlow n) :=
  rfl
theorem Vs_prop (hclosed : WeakStarClosed Sx) (hbarS : ρbar ∈ Sx) (n : ℕ) :
    UpperSemicontinuous (Vs E Sx ρbar ρlow n) ∧ ∀ w, |Vs E Sx ρbar ρlow n w| ≤ K0 E := by
  induction n with
  | zero => exact ⟨upperSemicontinuous_const, fun w => by simp [Vs, K0_nonneg]⟩
  | succ n ih =>
    rw [Vs_succ]
    refine ⟨top_usc E Sx ρbar ρlow hclosed hbarS _ ih.1 _ ih.2, fun w => ?_⟩
    calc _ ≤ (1 - E.δ) * K0 E + E.δ * K0 E :=
          top_bound E Sx ρbar ρlow hclosed hbarS _ ih.1 _ ih.2 w
      _ = K0 E := by ring
theorem Vs_step (hclosed : WeakStarClosed Sx) (hbarS : ρbar ∈ Sx) (n : ℕ) (w : ℝ) :
    |Vs E Sx ρbar ρlow (n + 1) w - Vs E Sx ρbar ρlow n w| ≤ K0 E * E.δ ^ n := by
  induction n generalizing w with
  | zero =>
    have h0 := Vs_prop E Sx ρbar ρlow hclosed hbarS 0
    rw [Vs_succ]
    show |Top E Sx ρbar ρlow (Vs E Sx ρbar ρlow 0) w - 0| ≤ K0 E * E.δ ^ 0
    rw [sub_zero, pow_zero, mul_one]
    calc _ ≤ (1 - E.δ) * K0 E + E.δ * K0 E :=
          top_bound E Sx ρbar ρlow hclosed hbarS _ h0.1 _ h0.2 w
      _ = K0 E := by ring
  | succ n ih =>
    have h0 := Vs_prop E Sx ρbar ρlow hclosed hbarS n
    have h1 := Vs_prop E Sx ρbar ρlow hclosed hbarS (n + 1)
    rw [Vs_succ, Vs_succ E Sx ρbar ρlow n]
    calc _ ≤ E.δ * (K0 E * E.δ ^ n) :=
          top_contract E Sx ρbar ρlow hclosed hbarS _ _ h1.1 h0.1 _ _ h1.2 h0.2 _ ih w
      _ = K0 E * E.δ ^ (n + 1) := by ring
theorem exists_fixed (hclosed : WeakStarClosed Sx) (hbarS : ρbar ∈ Sx) :
    ∃ V : ℝ → ℝ, UpperSemicontinuous V ∧ (∀ w, |V w| ≤ K0 E) ∧
      ∀ w, Top E Sx ρbar ρlow V w = V w := by
  set u := Vs E Sx ρbar ρlow with hu
  have hP := Vs_prop E Sx ρbar ρlow hclosed hbarS
  have hδ0 := E.δ_pos.le
  have hδ1 := E.δ_lt_one
  have hstep : ∀ w n, dist (u n w) (u (n + 1) w) ≤ K0 E * E.δ ^ n := fun w n => by
    rw [Real.dist_eq, abs_sub_comm]; exact Vs_step E Sx ρbar ρlow hclosed hbarS n w
  have hcs : ∀ w, CauchySeq fun n => u n w := fun w =>
    cauchySeq_of_le_geometric E.δ (K0 E) hδ1 (hstep w)
  set V : ℝ → ℝ := fun w => limUnder atTop fun n => u n w with hV
  have htend : ∀ w, Tendsto (fun n => u n w) atTop (𝓝 (V w)) := fun w =>
    (hcs w).tendsto_limUnder
  have hdist : ∀ n w, |u n w - V w| ≤ K0 E * E.δ ^ n / (1 - E.δ) := fun n w => by
    have := dist_le_of_le_geometric_of_tendsto E.δ (K0 E) hδ1 (hstep w) (htend w) n
    rwa [Real.dist_eq] at this
  have h0 : Tendsto (fun n : ℕ => K0 E * E.δ ^ n / (1 - E.δ)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_mul (K0 E)).div_const
      (1 - E.δ)
    simpa using this
  have hB : ∀ w, |V w| ≤ K0 E := fun w =>
    le_of_tendsto' (htend w).abs (fun n => (hP n).2 w)
  have hU : UpperSemicontinuous V := by
    intro w y hy
    have hε : 0 < (y - V w) / 3 := by linarith
    obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds hε)).exists
    have h1 := abs_le.1 (hdist n w)
    filter_upwards [(hP n).1 w (V w + 2 * ((y - V w) / 3)) (by linarith)] with w' hw'
    have h2 := abs_le.1 (hdist n w')
    linarith
  refine ⟨V, hU, hB, fun w => ?_⟩
  have hc : ∀ n, |Top E Sx ρbar ρlow V w - u (n + 1) w| ≤
      E.δ * (K0 E * E.δ ^ n / (1 - E.δ)) := fun n =>
    top_contract E Sx ρbar ρlow hclosed hbarS V (u n) hU (hP n).1 (K0 E) (K0 E) hB (hP n).2 _
      (fun w' => by rw [abs_sub_comm]; exact hdist n w') w
  have hlim : Tendsto (fun n : ℕ => E.δ * (K0 E * E.δ ^ n / (1 - E.δ)) +
      K0 E * E.δ ^ (n + 1) / (1 - E.δ)) atTop (𝓝 0) := by
    have := (h0.const_mul E.δ).add (h0.comp (tendsto_add_atTop_nat 1))
    simpa using this
  have hle : |Top E Sx ρbar ρlow V w - V w| ≤ 0 :=
    ge_of_tendsto' hlim fun n => (abs_sub_le _ _ _).trans (add_le_add (hc n) (hdist (n + 1) w))
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
end FE
end EX1
theorem exists_FESol {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
    (hclosed : WeakStarClosed Sx)
    (ρbar : ProbabilityMeasure (Belief Θ)) (hbar : IsBoundedPosetWith Sx ρbar)
    (ρlow : ProbabilityMeasure (Belief Θ)) (hlow : IsLeastInformative E Sx ρlow) :
    Nonempty (FESol E Sx ρbar ρlow) := by
  obtain ⟨V, hU, hB, hfix⟩ := EX1.exists_fixed E Sx ρbar ρlow hclosed hbar.1
  obtain ⟨f, hfm, hf⟩ := EX1.top_spec E Sx ρbar ρlow hclosed hbar.1 V hU _ hB
  refine ⟨⟨V, f, wlo E, hU.measurable, hfm, ⟨_, hB⟩, ⟨le_rfl, EX1.wlo_le_whi E ρbar⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · intro w hw
    have := (hf w).1
    rwa [EX1.projw_eq E ρbar hw] at this
  · intro w hw
    rw [(hf w).2.1, hfix]
  · intro w hw p hp
    rw [← hfix w]
    exact (hf w).2.2.1 p (by rwa [EX1.projw_eq E ρbar hw])
  · intro w hw
    rw [← hfix w, ← hfix (wlo E)]
    exact EX1.top_antitone E Sx ρbar ρlow hclosed hbar.1 V hU _ hB hw.1
end PPA
end PayPersuade


