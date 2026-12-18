-- Prove2me | Definitions.hex_95.hex_3c.Def_PayPersuade_PPA_PBGB
-- name    : PayPersuade_PPA_PBGB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:52:32.692661+00:00
-- url     : https://prove2.me/theorems/953c97ca-b050-50a9-83e5-4b73cb805625
-- title:
--   Paying and Persuading: garbled pullback to the maximal experiment (Lemma 5)
-- statement:
--   The garbled pullback towards a maximal experiment (Lemma 5 of *Paying and Persuading*, Appendix B), i.i.d. states.
--
--   Let $\mathcal S$ be a set of Bayes-plausible experiments with maximal element $\bar\rho\in\mathcal S$ and least-informative element $\underline\rho$, and let $\sigma$ be a contract with a measurable family of martingale couplings $\pi(h)$ of $\sigma$'s experiment at $h$ with $\bar\rho$. The garbled pullback from a history $g$ draws the recommendation as $\sigma$ would from $g$, then replaces the coarse posterior $\mu$ by a fine posterior $\bar\mu$ drawn from the coupling's conditional law given $\mu$, and pays
--   $$
--   \hat t(\bar\mu,a)=\max_b\mathbb E_{\bar\mu}u(b,\theta)-\mathbb E_{\bar\mu}u(a,\theta).
--   $$
--   The proved result (`exists_PB_GB`) packages it as `PBData` for the constant penal code $\underline\rho$: every stage experiment equals $\bar\rho$, the Receiver's obedient value is $u_{\bar\rho}$ (plus the optional extra transfers), the Sender's expected payoffs from actions are unchanged because the coupling is a martingale, and obedience is interim incentive compatible.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_8c.hex_d9.Def_PayPersuade_PPA_Defs
import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
import Definitions.hex_9d.hex_f1.Def_PayPersuade_PPA_BelB
import Definitions.hex_c4.hex_31.Def_PayPersuade_PPA_SL
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace PBGB
theorem intg_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {F : α → ℝ} (hF : Measurable F) (M : ℝ) (hM : ∀ x, |F x| ≤ M) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ fun x => by
    simpa [Real.norm_eq_abs] using hM x)
theorem integral_bind_bdd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [IsProbabilityMeasure m] (f : α → Measure β) (hf : Measurable f)
    (hfp : ∀ a, IsProbabilityMeasure (f a)) {F : β → ℝ} (hF : Measurable F) (M : ℝ)
    (hM : ∀ x, |F x| ≤ M) :
    ∫ x, F x ∂(m.bind f) = ∫ a, ∫ x, F x ∂(f a) ∂m := by
  let η : Kernel α β := ⟨f, hf⟩
  have : IsMarkovKernel η := ⟨fun a => hfp a⟩
  have hb : m.bind f = (η ∘ₖ Kernel.const Unit m) () := by
    rw [Kernel.comp_apply]; rfl
  rw [hb, Kernel.integral_comp]
  · rfl
  · exact intg_bdd _ hF M hM
theorem ae_eq_zero_of_bcf {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] (ρ : Measure X) [IsFiniteMeasure ρ] (ψ : X → ℝ)
    (hψ : Measurable ψ) (M : ℝ) (hM : ∀ x, |ψ x| ≤ M)
    (h : ∀ g : X →ᵇ ℝ, ∫ x, g x * ψ x ∂ρ = 0) : ∀ᵐ x ∂ρ, ψ x = 0 := by
  have hI : Integrable ψ ρ := intg_bdd ρ hψ M hM
  have h1 : IsFiniteMeasure (ρ.withDensity fun x => ENNReal.ofReal (ψ x)) :=
    isFiniteMeasure_withDensity_ofReal hI.2
  have h2 : IsFiniteMeasure (ρ.withDensity fun x => ENNReal.ofReal (-ψ x)) :=
    isFiniteMeasure_withDensity_ofReal hI.neg.2
  have key : ∀ g : X →ᵇ ℝ, ∀ φ : X → ℝ, Measurable φ → (∀ x, |φ x| ≤ M) →
      ∫ x, g x ∂(ρ.withDensity fun x => ENNReal.ofReal (φ x)) = ∫ x, max (φ x) 0 * g x ∂ρ := by
    intro g φ hφ hφM
    rw [integral_withDensity_eq_integral_toReal_smul (hφ.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal', smul_eq_mul]
  have heq : (ρ.withDensity fun x => ENNReal.ofReal (ψ x)) =
      (ρ.withDensity fun x => ENNReal.ofReal (-ψ x)) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [key g ψ hψ hM, key g (fun x => -ψ x) hψ.neg (fun x => by simpa using hM x)]
    have hg : ∀ x, |g x| ≤ ‖g‖ := fun x => by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
    have hb : ∀ φ : X → ℝ, (∀ x, |φ x| ≤ M) → ∀ x, |max (φ x) 0 * g x| ≤ M * ‖g‖ := by
      intro φ hφ x
      rw [abs_mul]
      have h0 : |max (φ x) 0| ≤ M := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hφ x)) ((abs_nonneg _).trans (hφ x))
      exact mul_le_mul h0 (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hφ x))
    have hi1 : Integrable (fun x => max (ψ x) 0 * g x) ρ :=
      intg_bdd ρ ((hψ.max measurable_const).mul g.continuous.measurable) (M * ‖g‖) (hb ψ hM)
    have hi2 : Integrable (fun x => max (-ψ x) 0 * g x) ρ :=
      intg_bdd ρ ((hψ.neg.max measurable_const).mul g.continuous.measurable) (M * ‖g‖)
        (hb (fun x => -ψ x) (fun x => by simpa using hM x))
    have hsub : ∫ x, max (ψ x) 0 * g x ∂ρ - ∫ x, max (-ψ x) 0 * g x ∂ρ = 0 := by
      rw [← integral_sub hi1 hi2]
      have : ∀ x, max (ψ x) 0 * g x - max (-ψ x) 0 * g x = g x * ψ x := by
        intro x
        rcases le_total 0 (ψ x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      simp_rw [this]; exact h g
    linarith
  have hfin : ∫⁻ x, ENNReal.ofReal (ψ x) ∂ρ ≠ ∞ := by
    have := h1.measure_univ_lt_top
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this
    exact this.ne
  have hae := (withDensity_eq_iff (μ := ρ) (f := fun x => ENNReal.ofReal (ψ x))
    (g := fun x => ENNReal.ofReal (-ψ x)) (by fun_prop) (by fun_prop) hfin).1 heq
  filter_upwards [hae] with x hx
  rcases lt_trichotomy (ψ x) 0 with hlt | heq0 | hgt
  · have : ENNReal.ofReal (-ψ x) ≠ 0 := by simp; linarith
    exact absurd (by rw [← hx]; simp [hlt.le]) this
  · exact heq0
  · have : ENNReal.ofReal (ψ x) ≠ 0 := by simp; linarith
    exact absurd (by rw [hx]; simp [hgt.le]) this
section Bary
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A]
theorem abs_int_le_of_bdd {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X → ℝ) (B : ℝ) (hB : ∀ x, |F x| ≤ B) : |∫ x, F x ∂ν| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := F) (C := B)
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hB x)
  simpa [Real.norm_eq_abs] using this
theorem exists_bound_w (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2) :
    ∃ B, ∀ a θ, |w a θ| ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  exact ⟨C, fun a θ => by simpa [Real.norm_eq_abs] using hC (a, θ) (mem_univ _)⟩
noncomputable def wBCF (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2) (a : A) :
    Θ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun θ => w a θ, hw.comp (continuous_const.prodMk continuous_id)⟩
theorem continuous_int_w (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2)
    (ν : Measure Θ) [IsProbabilityMeasure ν] : Continuous fun a => ∫ θ, w a θ ∂ν := by
  obtain ⟨B, hB⟩ := exists_bound_w w hw
  refine continuous_of_dominated (bound := fun _ => B) (fun a => ?_) (fun a => ae_of_all _
    fun θ => by simpa [Real.norm_eq_abs] using hB a θ) (integrable_const B)
    (ae_of_all _ fun θ => hw.comp (continuous_id.prodMk continuous_const))
  exact (hw.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
theorem continuous_belief_int_w (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2)
    (a : A) : Continuous fun μ : Belief Θ => ∫ θ, w a θ ∂(μ : Measure Θ) := by
  have := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (wBCF w hw a)
  simpa [wBCF] using this
theorem continuous_int_int_w (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2)
    (ν : Measure (Belief Θ)) [IsProbabilityMeasure ν] :
    Continuous fun a => ∫ μ, (∫ θ, w a θ ∂(μ : Measure Θ)) ∂ν := by
  obtain ⟨B, hB⟩ := exists_bound_w w hw
  refine continuous_of_dominated (bound := fun _ => B) (fun a => ?_) (fun a => ae_of_all _
    fun μ => ?_) (integrable_const B) (ae_of_all _ fun μ => continuous_int_w w hw _)
  · exact (continuous_belief_int_w w hw a).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using abs_int_le_of_bdd (μ : Measure Θ) _ B (hB a)
theorem bary_ae (ρ : Measure (Belief Θ)) [IsProbabilityMeasure ρ]
    (κ : Kernel (Belief Θ) (Belief Θ)) [IsMarkovKernel κ]
    (hmart : ∀ (g : Belief Θ →ᵇ ℝ) (f : Θ →ᵇ ℝ),
      ∫ p, g p.1 * (∫ θ, f θ ∂(p.2 : Measure Θ) - ∫ θ, f θ ∂(p.1 : Measure Θ)) ∂(ρ ⊗ₘ κ) = 0)
    (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2) :
    ∀ᵐ μ ∂ρ, ∀ a, ∫ μ', (∫ θ, w a θ ∂(μ' : Measure Θ)) ∂(κ μ) = ∫ θ, w a θ ∂(μ : Measure Θ) := by
  have step : ∀ f : Θ →ᵇ ℝ, ∀ᵐ μ ∂ρ,
      ∫ μ', (∫ θ, f θ ∂(μ' : Measure Θ)) ∂(κ μ) - ∫ θ, f θ ∂(μ : Measure Θ) = 0 := by
    intro f
    set I : Belief Θ → ℝ := fun ν => ∫ θ, f θ ∂(ν : Measure Θ) with hIdef
    have hIc : Continuous I := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
    have hIb : ∀ ν, |I ν| ≤ ‖f‖ := fun ν => abs_int_le_of_bdd _ _ _ fun θ => by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm θ
    have hJm : Measurable fun μ => ∫ μ', I μ' ∂(κ μ) :=
      (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        (f := fun p : Belief Θ × Belief Θ => I p.2)
        (hIc.measurable.comp measurable_snd).stronglyMeasurable).measurable
    refine ae_eq_zero_of_bcf ρ _ (hJm.sub hIc.measurable) (2 * ‖f‖) (fun μ => ?_) (fun g => ?_)
    · have h1 := abs_int_le_of_bdd (κ μ) I ‖f‖ hIb
      have h2 := hIb μ
      calc |∫ μ', I μ' ∂(κ μ) - I μ| ≤ |∫ μ', I μ' ∂(κ μ)| + |I μ| := abs_sub _ _
        _ ≤ 2 * ‖f‖ := by linarith
    · have hg : ∀ x, |g x| ≤ ‖g‖ := fun x => by
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
      have hF : Integrable (fun p : Belief Θ × Belief Θ => g p.1 * (I p.2 - I p.1)) (ρ ⊗ₘ κ) := by
        refine intg_bdd _ ((g.continuous.measurable.comp measurable_fst).mul
          ((hIc.measurable.comp measurable_snd).sub (hIc.measurable.comp measurable_fst)))
          (‖g‖ * (2 * ‖f‖)) (fun p => ?_)
        rw [abs_mul]
        refine mul_le_mul (hg _) ?_ (abs_nonneg _) (norm_nonneg _)
        calc |I p.2 - I p.1| ≤ |I p.2| + |I p.1| := abs_sub _ _
          _ ≤ 2 * ‖f‖ := by linarith [hIb p.2, hIb p.1]
      have := hmart g f
      rw [Measure.integral_compProd hF] at this
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun μ => ?_)
      simp only
      rw [integral_const_mul, integral_sub (intg_bdd _ hIc.measurable ‖f‖ hIb)
        (integrable_const _), integral_const]
      simp [hIdef]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  have : Countable D := hDc.to_subtype
  have hall : ∀ᵐ μ ∂ρ, ∀ a : D,
      ∫ μ', (∫ θ, w a θ ∂(μ' : Measure Θ)) ∂(κ μ) - ∫ θ, w a θ ∂(μ : Measure Θ) = 0 := by
    rw [ae_all_iff]
    intro a
    simpa [wBCF] using step (wBCF w hw a)
  filter_upwards [hall] with μ hμ a
  have hc : Continuous fun a =>
      ∫ μ', (∫ θ, w a θ ∂(μ' : Measure Θ)) ∂(κ μ) - ∫ θ, w a θ ∂(μ : Measure Θ) :=
    (continuous_int_int_w w hw (κ μ)).sub (continuous_int_w w hw (μ : Measure Θ))
  have hcl : IsClosed {a | ∫ μ', (∫ θ, w a θ ∂(μ' : Measure Θ)) ∂(κ μ) -
      ∫ θ, w a θ ∂(μ : Measure Θ) = 0} := isClosed_eq hc continuous_const
  have hsub : D ⊆ {a | ∫ μ', (∫ θ, w a θ ∂(μ' : Measure Θ)) ∂(κ μ) -
      ∫ θ, w a θ ∂(μ : Measure Θ) = 0} := fun a ha => hμ ⟨a, ha⟩
  have := hcl.closure_subset_iff.2 hsub (hDd.closure_eq ▸ mem_univ a)
  exact sub_eq_zero.1 this
end Bary
section Constr
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
theorem measurable_intw (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2) :
    Measurable fun z : Belief Θ × A => ∫ θ, w z.2 θ ∂(z.1 : Measure Θ) := by
  have := (StronglyMeasurable.integral_kernel_prod_right'
    (κ := (beliefKernel Θ).comap (fun z : Belief Θ × A => z.1) measurable_fst)
    (f := fun p : (Belief Θ × A) × Θ => w p.1.2 p.2)
    (hw.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable).measurable
  exact this
noncomputable def PiK (π : ∀ n, Hist Θ A S n → Cpl Θ) (hπm : ∀ n, Measurable (π n)) (s : ℕ) :
    Kernel (Hist Θ A S s) (Belief Θ × Belief Θ) :=
  ⟨fun h => ((π s h : ProbabilityMeasure _) : Measure (Belief Θ × Belief Θ)),
    measurable_subtype_coe.comp (hπm s)⟩
instance (π : ∀ n, Hist Θ A S n → Cpl Θ) (hπm : ∀ n, Measurable (π n)) (s : ℕ) :
    IsMarkovKernel (PiK π hπm s) :=
  ⟨fun h => by
    change IsProbabilityMeasure ((π s h : Cpl Θ) : Measure (Belief Θ × Belief Θ))
    infer_instance⟩
noncomputable def condK [Nonempty (Belief Θ)] (π : ∀ n, Hist Θ A S n → Cpl Θ) (hπm : ∀ n, Measurable (π n)) (s : ℕ) :
    Kernel (Hist Θ A S s × Belief Θ) (Belief Θ) :=
  (PiK π hπm s).condKernel
instance [Nonempty (Belief Θ)] (π : ∀ n, Hist Θ A S n → Cpl Θ) (hπm : ∀ n, Measurable (π n))
    (s : ℕ) : IsMarkovKernel (condK π hπm s) := by
  unfold condK; infer_instance
variable {E : Env Θ A S} {μ₀ : Belief Θ}
noncomputable def Lk (σ : Contract E μ₀) (pen : PenalCode Θ A S) (m s : ℕ) :
    Kernel (Hist Θ A S m) (Hist Θ A S s) :=
  Kernel.map ⟨contLaw σ pen RStrategy.obey m, measurable_contLaw σ pen RStrategy.obey m⟩
    (fun x : Path Θ A S => x.hist s)
theorem measurable_pathHist (s : ℕ) : Measurable fun x : Path Θ A S => x.hist s :=
  Preorder.measurable_frestrictLe s
instance (σ : Contract E μ₀) (pen : PenalCode Θ A S) (m s : ℕ) : IsMarkovKernel (Lk σ pen m s) := by
  unfold Lk
  have : IsMarkovKernel (⟨contLaw σ pen RStrategy.obey m,
      measurable_contLaw σ pen RStrategy.obey m⟩ : Kernel (Hist Θ A S m) (Path Θ A S)) :=
    ⟨fun h => isProbabilityMeasure_contLaw σ pen RStrategy.obey m h⟩
  exact Kernel.IsMarkovKernel.map _ (measurable_pathHist s)
variable [Nonempty (Belief Θ)]
noncomputable def Gk (σ : Contract E μ₀) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (s : ℕ) : Kernel (Hist Θ A S s) (Belief Θ × A) :=
  Kernel.map ((σ.stage s) ⊗ₖ ((condK π hπm s).comap
    (fun p : Hist Θ A S s × (Belief Θ × A) => (p.1, p.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    (fun p : (Belief Θ × A) × Belief Θ => (p.2, p.1.2))
instance (σ : Contract E μ₀) (π : ∀ n, Hist Θ A S n → Cpl Θ) (hπm : ∀ n, Measurable (π n))
    (s : ℕ) : IsMarkovKernel (Gk σ π hπm s) := by
  unfold Gk
  exact Kernel.IsMarkovKernel.map _ (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
noncomputable def stgGB (σ : Contract E μ₀) (pen : PenalCode Θ A S)
    (π : ∀ n, Hist Θ A S n → Cpl Θ) (hπm : ∀ n, Measurable (π n)) (m s : ℕ) :
    Kernel (Hist Θ A S m × Hist Θ A S s) (Belief Θ × A) :=
  (Gk σ π hπm s ∘ₖ Lk σ pen m s).comap Prod.fst measurable_fst
instance (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (m s : ℕ) : IsMarkovKernel (stgGB σ pen π hπm m s) := by
  unfold stgGB; infer_instance
variable (ρbar : ProbabilityMeasure (Belief Θ))
theorem Gk_apply (σ : Contract E μ₀) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (s : ℕ) (h : Hist Θ A S s) :
    Gk σ π hπm s h = ((σ.stage s h) ⊗ₘ (Kernel.sectR (condK π hπm s) h).comap
      (fun z : Belief Θ × A => z.1) measurable_fst).map
      (fun p : (Belief Θ × A) × Belief Θ => (p.2, p.1.2)) := by
  unfold Gk
  rw [Kernel.map_apply _ (by fun_prop), Kernel.compProd_apply_eq_compProd_sectR]
  rfl
theorem Gk_marg (σ : Contract E μ₀) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (hπ : ∀ n h, CouplingOf (σ.experiment n h) ρbar (π n h))
    (s : ℕ) (h : Hist Θ A S s) :
    (Gk σ π hπm s h).map Prod.fst = (ρbar : Measure (Belief Θ)) := by
  have hdis : (PiK π hπm s).fst ⊗ₖ condK π hπm s = PiK π hπm s := by
    unfold condK; exact Kernel.disintegrate _ _
  have hc := hπ s h
  ext B hB
  rw [← hc.2.1, Measure.map_apply measurable_fst hB,
    Measure.map_apply measurable_snd hB]
  rw [Gk_apply, Measure.map_apply (by fun_prop) (measurable_fst hB), Measure.compProd_apply
      ((by fun_prop : Measurable fun p : (Belief Θ × A) × Belief Θ => (p.2, p.1.2))
        (measurable_fst hB))]
  have e2 : ((π s h : ProbabilityMeasure _) : Measure (Belief Θ × Belief Θ)) (Prod.snd ⁻¹' B) =
      ((PiK π hπm s).fst ⊗ₖ condK π hπm s) h (Prod.snd ⁻¹' B) := by
    rw [hdis]; rfl
  rw [e2, Kernel.compProd_apply (measurable_snd hB), Kernel.fst_apply]
  have e3 : (PiK π hπm s h).map Prod.fst = (σ.stage s h).map Prod.fst := hc.1
  rw [e3, lintegral_map _ measurable_fst]
  · rfl
  · exact (Kernel.measurable_coe _ hB).comp measurable_prodMk_left
theorem Gk_bary (σ : Contract E μ₀) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (hπ : ∀ n h, CouplingOf (σ.experiment n h) ρbar (π n h))
    (s : ℕ) (h : Hist Θ A S s) (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2) :
    ∫ z, (∫ θ, w z.2 θ ∂(z.1 : Measure Θ)) ∂(Gk σ π hπm s h) =
      ∫ z, (∫ θ, w z.2 θ ∂(z.1 : Measure Θ)) ∂(σ.stage s h) := by
  obtain ⟨B, hB⟩ := exists_bound_w w hw
  have hFm := measurable_intw w hw
  have hFb : ∀ z : Belief Θ × A, |∫ θ, w z.2 θ ∂(z.1 : Measure Θ)| ≤ B := fun z =>
    abs_int_le_of_bdd _ _ B (hB z.2)
  set κ := (Kernel.sectR (condK π hπm s) h) with hκ
  have hc := hπ s h
  have hdis : (PiK π hπm s).fst ⊗ₖ condK π hπm s = PiK π hπm s := by
    unfold condK; exact Kernel.disintegrate _ _
  have hπeq : ((π s h : Cpl Θ) : Measure (Belief Θ × Belief Θ)) =
      (((π s h : Cpl Θ) : Measure (Belief Θ × Belief Θ)).map Prod.fst) ⊗ₘ κ := by
    have : PiK π hπm s h = ((PiK π hπm s).fst ⊗ₖ condK π hπm s) h := by rw [hdis]
    rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.fst_apply] at this
    exact this
  have : IsProbabilityMeasure
      (((π s h : Cpl Θ) : Measure (Belief Θ × Belief Θ)).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hbary := bary_ae (((π s h : Cpl Θ) : Measure (Belief Θ × Belief Θ)).map Prod.fst) κ
    (fun g f => by rw [← hπeq]; exact hc.2.2 g f) w hw
  rw [hc.1] at hbary
  have hbary' : ∀ᵐ z ∂(σ.stage s h), ∀ a, ∫ μ', (∫ θ, w a θ ∂(μ' : Measure Θ)) ∂(κ z.1) =
      ∫ θ, w a θ ∂(z.1 : Measure Θ) := ae_of_ae_map measurable_fst.aemeasurable hbary
  rw [Gk_apply, integral_map (by fun_prop) hFm.aestronglyMeasurable]
  have hint : Integrable (fun x : (Belief Θ × A) × Belief Θ =>
      ∫ θ, w (x.2, x.1.2).2 θ ∂(((x.2, x.1.2).1 : Belief Θ) : Measure Θ))
      ((σ.stage s h) ⊗ₘ (Kernel.sectR (condK π hπm s) h).comap
        (fun z : Belief Θ × A => z.1) measurable_fst) :=
    intg_bdd _ (hFm.comp (by fun_prop : Measurable fun p : (Belief Θ × A) × Belief Θ =>
      (p.2, p.1.2))) B (fun p => hFb _)
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae (hbary'.mono fun z hz => ?_)
  exact hz z.2
end Constr
section Markov
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
variable {E : Env Θ A S} {μ₀ : Belief Θ}
theorem int_hist (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (n : ℕ)
    (h : Hist Θ A S n) (G : Hist Θ A S n → ℝ) (hG : Measurable G) :
    ∫ x, G (x.hist n) ∂contLaw c pen σR n h = G h := by
  rw [← integral_map (measurable_pathHist n).aemeasurable hG.aestronglyMeasurable,
    contLaw_hist, integral_dirac' _ _ hG.stronglyMeasurable]
theorem trunc_append {t : ℕ} (g : Hist Θ A S t) (r : Rec Θ A S) :
    Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) (Nat.le_succ t) (g.append r) = g := by
  funext i
  have hi : (i : ℕ) ≤ t := Finset.mem_Iic.1 i.2
  simp [Hist.append, hi]
theorem measurable_innerStep (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (t : ℕ) (F : Hist Θ A S t × Rec Θ A S → ℝ) (hF : Measurable F) :
    Measurable fun h : Hist Θ A S t => ∫ r, F (h, r) ∂stepKernel c pen σR t h :=
  (StronglyMeasurable.integral_kernel_prod_right' (κ := stepKernel c pen σR t) (f := F)
    hF.stronglyMeasurable).measurable
theorem measurable_pathRec (t : ℕ) : Measurable fun x : Path Θ A S => x.rec t :=
  measurable_pi_apply (t + 1)
theorem markov_step (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (t : ℕ)
    (F : Hist Θ A S t × Rec Θ A S → ℝ) (hF : Measurable F) (M : ℝ) (hM : ∀ p, |F p| ≤ M) :
    ∀ n m (g : Hist Θ A S m), m + n = t →
      ∫ x, F (x.hist t, x.rec t) ∂contLaw c pen σR m g =
        ∫ x, (∫ r, F (x.hist t, r) ∂stepKernel c pen σR t (x.hist t)) ∂contLaw c pen σR m g := by
  have hL : Measurable fun x : Path Θ A S => F (x.hist t, x.rec t) :=
    hF.comp ((measurable_pathHist t).prodMk (measurable_pathRec t))
  have hR : Measurable fun x : Path Θ A S =>
      ∫ r, F (x.hist t, r) ∂stepKernel c pen σR t (x.hist t) :=
    (measurable_innerStep c pen σR t F hF).comp (measurable_pathHist t)
  have hRb : ∀ x : Path Θ A S, |∫ r, F (x.hist t, r) ∂stepKernel c pen σR t (x.hist t)| ≤ M :=
    fun x => abs_int_le_of_bdd _ _ M (fun r => hM _)
  have hbm : ∀ m (g : Hist Θ A S m),
      Measurable fun r : Rec Θ A S => contLaw c pen σR (m + 1) (g.append r) := fun m g =>
    (measurable_contLaw c pen σR (m + 1)).comp ((measurable_append m).comp measurable_prodMk_left)
  have hbp : ∀ m (g : Hist Θ A S m) (r : Rec Θ A S),
      IsProbabilityMeasure (contLaw c pen σR (m + 1) (g.append r)) := fun m g r =>
    isProbabilityMeasure_contLaw c pen σR (m + 1) _
  intro n
  induction n with
  | zero =>
    intro m g hm
    obtain rfl : m = t := by omega
    rw [int_hist c pen σR m g _ (measurable_innerStep c pen σR m F hF)]
    conv_lhs => rw [contLaw_eq_bind c pen σR m g]
    rw [integral_bind_bdd _ _ (hbm m g) (hbp m g) hL M (fun x => hM _)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    let G : Hist Θ A S (m + 1) → ℝ := fun y =>
      F (Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) (Nat.le_succ m) y, y.last)
    have hG : Measurable G :=
      hF.comp ((Preorder.measurable_frestrictLe₂ (X := fun _ => Rec Θ A S)
        (Nat.le_succ m)).prodMk (measurable_pi_apply (⟨m + 1, Finset.mem_Iic.2 le_rfl⟩ :
          Finset.Iic (m + 1))))
    calc ∫ x, F (x.hist m, x.rec m) ∂contLaw c pen σR (m + 1) (g.append r)
        = ∫ x, G (x.hist (m + 1)) ∂contLaw c pen σR (m + 1) (g.append r) := rfl
      _ = G (g.append r) := int_hist c pen σR (m + 1) (g.append r) G hG
      _ = F (g, r) := by simp only [G, trunc_append, append_last]
  | succ n ih =>
    intro m g hm
    rw [contLaw_eq_bind c pen σR m g,
      integral_bind_bdd _ _ (hbm m g) (hbp m g) hL M (fun x => hM _),
      integral_bind_bdd _ _ (hbm m g) (hbp m g) hR M hRb]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    exact ih (m + 1) (g.append r) (by omega)
noncomputable def obeyRecK (E : Env Θ A S) : Kernel (Belief Θ × A) (Rec Θ A S) :=
  Kernel.map ((Kernel.deterministic id measurable_id) ×ₖ
    ((E.signalKernel.comap Prod.fst measurable_fst) ×ₖ
      Kernel.const (Belief Θ × A) (volume : Measure unitInterval)))
    (fun p : (Belief Θ × A) × (S × unitInterval) => (p.1.1, p.1.2, p.1.2, p.2.1, p.2.2))
theorem obeyRecK_eq (E : Env Θ A S) :
    (fun z : Belief Θ × A => ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
      (fun y => (z.1, z.2, z.2, y.1, y.2))) = ⇑(obeyRecK E) := by
  funext z
  unfold obeyRecK
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply, id, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
theorem int_step_obey (c : Contract E μ₀) (pen : PenalCode Θ A S) (t : ℕ) (h : Hist Θ A S t)
    (hd : ¬ Deviated h) (F : Rec Θ A S → ℝ) (hF : Measurable F) (M : ℝ) (hM : ∀ r, |F r| ≤ M) :
    ∫ r, F r ∂stepKernel c pen RStrategy.obey t h =
      ∫ z, (∫ y, F (z.1, z.2, z.2, y.1, y.2)
        ∂((E.signalKernel z.1).prod (volume : Measure unitInterval))) ∂c.stage t h := by
  rw [stepKernel_obey c pen t h hd]
  have hmeas : Measurable (fun z : Belief Θ × A =>
      ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
        (fun y => (z.1, z.2, z.2, y.1, y.2))) := by
    rw [obeyRecK_eq]; exact (obeyRecK E).measurable
  rw [integral_bind_bdd _ _ hmeas (fun z => Measure.isProbabilityMeasure_map (by fun_prop))
    hF M hM]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact integral_map (by fun_prop) hF.aestronglyMeasurable
end Markov
theorem summable_geo_bdd (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ j, |a j| ≤ M) : Summable fun j => δ ^ j * a j := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left M) fun j => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul_of_nonneg_right (ha j) (pow_nonneg h0 j)
theorem tsum_lin (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) (a b : ℕ → ℝ) (Ma Mb : ℝ)
    (ha : ∀ j, |a j| ≤ Ma) (hb : ∀ j, |b j| ≤ Mb) (α β γ : ℝ) :
    (1 - δ) * ∑' j, δ ^ j * (α + β * a j + γ * b j) =
      α + β * ((1 - δ) * ∑' j, δ ^ j * a j) + γ * ((1 - δ) * ∑' j, δ ^ j * b j) := by
  have sa := summable_geo_bdd δ h0 h1 a Ma ha
  have sb := summable_geo_bdd δ h0 h1 b Mb hb
  have sg := summable_geometric_of_lt_one h0 h1
  have e : (fun j => δ ^ j * (α + β * a j + γ * b j)) =
      fun j => (α * δ ^ j + β * (δ ^ j * a j)) + γ * (δ ^ j * b j) := by
    funext j; ring
  rw [e, (sg.mul_left α |>.add (sa.mul_left β)).tsum_add (sb.mul_left γ),
    (sg.mul_left α).tsum_add (sa.mul_left β), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one h0 h1]
  have : (1 - δ) ≠ 0 := by linarith
  field_simp
theorem tsum_avg_ge (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) (a : ℕ → ℝ) (M c : ℝ)
    (ha : ∀ j, |a j| ≤ M) (hc : ∀ j, c ≤ a j) :
    c ≤ (1 - δ) * ∑' j, δ ^ j * a j := by
  have sa := summable_geo_bdd δ h0 h1 a M ha
  have sg := summable_geometric_of_lt_one h0 h1
  have : ∑' j, δ ^ j * c ≤ ∑' j, δ ^ j * a j :=
    (sg.mul_right c).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hc j) (pow_nonneg h0 j)) sa
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1] at this
  have hpos : 0 < 1 - δ := by linarith
  calc c = (1 - δ) * ((1 - δ)⁻¹ * c) := by field_simp
    _ ≤ (1 - δ) * ∑' j, δ ^ j * a j := mul_le_mul_of_nonneg_left this hpos.le
theorem abs_tsum_avg_le (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ j, |a j| ≤ M) : |(1 - δ) * ∑' j, δ ^ j * a j| ≤ M := by
  have h1' := tsum_avg_ge δ h0 h1 a M (-M) ha (fun j => (abs_le.1 (ha j)).1)
  have h2' := tsum_avg_ge δ h0 h1 (fun j => -a j) M (-M) (fun j => by simpa using ha j)
    (fun j => by have := (abs_le.1 (ha j)).2; linarith)
  have e : (1 - δ) * ∑' j, δ ^ j * (-a j) = -((1 - δ) * ∑' j, δ ^ j * a j) := by
    simp only [mul_neg, tsum_neg]
  rw [e] at h2'
  exact abs_le.2 ⟨h1', by linarith⟩
section Values
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
variable {E : Env Θ A S} {μ₀ : Belief Θ}
theorem extends_trans {a b c : ℕ} {ha : Hist Θ A S a} {hb : Hist Θ A S b} {hc : Hist Θ A S c}
    (h1 : Extends ha hb) (h2 : Extends hb hc) : Extends ha hc := by
  obtain ⟨l1, e1⟩ := h1
  obtain ⟨l2, e2⟩ := h2
  refine ⟨l2.trans l1, ?_⟩
  rw [← e2, ← e1]
  rfl
theorem extends_refl {a : ℕ} (h : Hist Θ A S a) : Extends h h := ⟨le_rfl, by funext i; rfl⟩
theorem extends_append {a : ℕ} (h : Hist Θ A S a) (r : Rec Θ A S) : Extends (h.append r) h :=
  ⟨Nat.le_succ a, trunc_append h r⟩
theorem measurable_postAct : Measurable fun r : Rec Θ A S => (r.post, r.act) := by
  unfold Rec.post Rec.act; fun_prop
variable [Nonempty (Belief Θ)]
noncomputable def nuK (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (m t : ℕ) : Kernel (Hist Θ A S m) (Belief Θ × A) :=
  Gk σ π hπm t ∘ₖ Lk σ pen m t
instance (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (m t : ℕ) : IsMarkovKernel (nuK σ pen π hπm m t) := by
  unfold nuK; infer_instance
variable (ρbar : ProbabilityMeasure (Belief Θ))
theorem nu_marg (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (hπ : ∀ n h, CouplingOf (σ.experiment n h) ρbar (π n h))
    (m t : ℕ) (g : Hist Θ A S m) :
    ((nuK σ pen π hπm m t) g).map Prod.fst = (ρbar : Measure (Belief Θ)) := by
  ext B hB
  rw [Measure.map_apply measurable_fst hB, nuK, Kernel.comp_apply,
    Measure.bind_apply (measurable_fst hB) (Kernel.aemeasurable _)]
  have : ∀ h, Gk σ π hπm t h (Prod.fst ⁻¹' B) = (ρbar : Measure (Belief Θ)) B := fun h => by
    rw [← Measure.map_apply measurable_fst hB, Gk_marg ρbar σ π hπm hπ t h]
  simp_rw [this]
  rw [lintegral_const, measure_univ, mul_one]
theorem nu_int (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (m t : ℕ) (g : Hist Θ A S m) (W : Belief Θ × A → ℝ)
    (hW : Measurable W) (M : ℝ) (hM : ∀ z, |W z| ≤ M) :
    ∫ z, W z ∂(nuK σ pen π hπm m t g) =
      ∫ x, (∫ z, W z ∂(Gk σ π hπm t (x.hist t))) ∂contLaw σ pen RStrategy.obey m g := by
  have hin : Measurable fun h => ∫ z, W z ∂(Gk σ π hπm t h) :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := Gk σ π hπm t)
      (f := fun p => W p.2) (hW.comp measurable_snd).stronglyMeasurable).measurable
  rw [nuK, Kernel.integral_comp (intg_bdd _ hW M hM), Lk,
    Kernel.map_apply _ (measurable_pathHist t)]
  exact integral_map (measurable_pathHist t).aemeasurable hin.aestronglyMeasurable
theorem sigma_e (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (hπ : ∀ n h, CouplingOf (σ.experiment n h) ρbar (π n h))
    (w : A → Θ → ℝ) (hw : Continuous fun p : A × Θ => w p.1 p.2)
    (m : ℕ) (g : Hist Θ A S m) (hg : ¬ Deviated g) (t : ℕ) (hmt : m ≤ t) :
    ∫ x, (∫ θ, w (x.rec t).act θ ∂(((x.rec t).post : Belief Θ) : Measure Θ))
        ∂contLaw σ pen RStrategy.obey m g =
      ∫ z, (∫ θ, w z.2 θ ∂(z.1 : Measure Θ)) ∂(nuK σ pen π hπm m t g) := by
  obtain ⟨B, hB⟩ := exists_bound_w w hw
  have hWm := measurable_intw w hw
  have hWb : ∀ z : Belief Θ × A, |∫ θ, w z.2 θ ∂(z.1 : Measure Θ)| ≤ B := fun z =>
    abs_int_le_of_bdd _ _ B (hB z.2)
  have hrm := measurable_postAct (Θ := Θ) (A := A) (S := S)
  have := markov_step σ pen RStrategy.obey t
    (fun p => (fun z : Belief Θ × A => ∫ θ, w z.2 θ ∂(z.1 : Measure Θ)) (p.2.post, p.2.act))
    (hWm.comp (hrm.comp measurable_snd)) B (fun p => hWb _) (t - m) m g (by omega)
  refine this.trans ?_
  rw [nu_int σ pen π hπm m t g _ hWm B hWb]
  refine integral_congr_ae ((ae_notDeviated_contLaw σ pen m g hg t).mono fun x hx => ?_)
  have e1 := int_step_obey σ pen t (x.hist t) hx
    (fun r => (fun z : Belief Θ × A => ∫ θ, w z.2 θ ∂(z.1 : Measure Θ)) (r.post, r.act))
    (hWm.comp hrm) B (fun r => hWb _)
  refine e1.trans ?_
  show _ = ∫ z, (∫ θ, w z.2 θ ∂(z.1 : Measure Θ)) ∂(Gk σ π hπm t (x.hist t))
  rw [Gk_bary ρbar σ π hπm hπ t (x.hist t) w hw]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Rec.post, Rec.act]
  rw [integral_const]
  simp
theorem cprime_flow (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (c' : Contract E μ₀) (q : ℝ) (m : ℕ) (g h : Hist Θ A S m)
    (hF : FollowsPB c' (stgGB σ pen π hπm) (tStat E) m g h q)
    (s : ℕ) (h' : Hist Θ A S s) (hext : Extends h' h) (hd' : ¬ Deviated h') (t : ℕ)
    (hst : s ≤ t) (Φ : Belief Θ × A → ℝ → ℝ)
    (hΦ : Measurable fun p : (Belief Θ × A) × ℝ => Φ p.1 p.2) (M : ℝ)
    (hM : ∀ z τ, 0 ≤ τ → τ ≤ E.C → |Φ z τ| ≤ M) :
    ∫ x, Φ ((x.rec t).post, (x.rec t).act) (paidTransfer c' t (x.hist t) (x.rec t))
        ∂contLaw c' pen RStrategy.obey s h' =
      ∫ z, Φ z (tStat E z + q * (E.C - tStat E z)) ∂(nuK σ pen π hπm m t g) := by
  have hrm := measurable_postAct (Θ := Θ) (A := A) (S := S)
  set F : Hist Θ A S t × Rec Θ A S → ℝ := fun p =>
    Φ (p.2.post, p.2.act) (paidTransfer c' t p.1 p.2) with hFdef
  have hFm : Measurable F :=
    hΦ.comp ((hrm.comp measurable_snd).prodMk (measurable_paidTransfer c' t))
  have hFb : ∀ p, |F p| ≤ M := fun p =>
    hM _ _ (paidTransfer_nonneg c' t p.1 p.2) (paidTransfer_le c' t p.1 p.2)
  have := markov_step c' pen RStrategy.obey t F hFm M hFb (t - s) s h' (by omega)
  refine this.trans ?_
  have hconst : ∀ᵐ x ∂contLaw c' pen RStrategy.obey s h',
      (∫ r, F (x.hist t, r) ∂stepKernel c' pen RStrategy.obey t (x.hist t)) =
        ∫ z, Φ z (tStat E z + q * (E.C - tStat E z)) ∂(nuK σ pen π hπm m t g) := by
    filter_upwards [ae_extends_contLaw c' pen RStrategy.obey s h' t hst,
      ae_notDeviated_contLaw c' pen s h' hd' t] with x hx1 hx2
    obtain ⟨hst', hfol⟩ := hF t (x.hist t) (extends_trans hx1 hext) hx2
    have e1 := int_step_obey c' pen t (x.hist t) hx2 (fun r => F (x.hist t, r))
      (hFm.comp measurable_prodMk_left) M (fun r => hFb _)
    refine e1.trans ?_
    rw [hst', show stgGB σ pen π hπm m t (g, x.hist t) = nuK σ pen π hπm m t g from rfl]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hpt : ∀ y : S × unitInterval,
        paidTransfer c' t (x.hist t) (z.1, z.2, z.2, y.1, y.2) =
          tStat E z + q * (E.C - tStat E z) := by
      intro y
      unfold paidTransfer
      rw [if_neg (by simp [Rec.recAct, Rec.act, hx2])]
      exact hfol z
    simp only [hFdef, hpt, Rec.post, Rec.act]
    rw [integral_const]
    simp
  have := isProbabilityMeasure_contLaw c' pen RStrategy.obey s h'
  rw [integral_congr_ae hconst, integral_const]
  simp
theorem rec_closed (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (c' : Contract E μ₀) (q : ℝ) (m : ℕ) (g h : Hist Θ A S m)
    (hF : FollowsPB c' (stgGB σ pen π hπm) (tStat E) m g h q)
    (s : ℕ) (h' : Hist Θ A S s) (hext : Extends h' h) (hd' : ¬ Deviated h') :
    recValueAt c' pen RStrategy.obey s h' = (1 - E.δ) * ∑' j : ℕ, E.δ ^ j *
      ∫ z, (E.expU z.1 z.2 + (tStat E z + q * (E.C - tStat E z)))
        ∂(nuK σ pen π hπm m (s + j) g) := by
  unfold recValueAt discounted
  congr 1
  refine tsum_congr fun j => ?_
  congr 1
  refine cprime_flow σ pen π hπm c' q m g h hF s h' hext hd' (s + j) (by omega)
    (fun z τ => E.expU z.1 z.2 + τ)
    (((measurable_expU E).comp measurable_fst).add measurable_snd)
    (supNorm E.u + E.C) (fun z τ h0 h1 => ?_)
  calc |E.expU z.1 z.2 + τ| ≤ |E.expU z.1 z.2| + |τ| := abs_add_le _ _
    _ ≤ supNorm E.u + E.C := by
      rw [abs_of_nonneg h0]; linarith [abs_expU_le E z.1 z.2]
theorem sen_closed (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (c' : Contract E μ₀) (q : ℝ) (m : ℕ) (g h : Hist Θ A S m)
    (hF : FollowsPB c' (stgGB σ pen π hπm) (tStat E) m g h q)
    (s : ℕ) (h' : Hist Θ A S s) (hext : Extends h' h) (hd' : ¬ Deviated h') :
    senValueAt c' pen s h' = (1 - E.δ) * ∑' j : ℕ, E.δ ^ j *
      ∫ z, (E.expV z.1 z.2 - E.k * (tStat E z + q * (E.C - tStat E z)))
        ∂(nuK σ pen π hπm m (s + j) g) := by
  unfold senValueAt discounted
  congr 1
  refine tsum_congr fun j => ?_
  congr 1
  refine cprime_flow σ pen π hπm c' q m g h hF s h' hext hd' (s + j) (by omega)
    (fun z τ => E.expV z.1 z.2 - E.k * τ)
    (((measurable_expV E).comp measurable_fst).sub (measurable_snd.const_mul _))
    (supNorm E.v + E.k * E.C) (fun z τ h0 h1 => ?_)
  have hk := E.k_pos
  calc |E.expV z.1 z.2 - E.k * τ| ≤ |E.expV z.1 z.2| + |E.k * τ| := abs_sub _ _
    _ ≤ supNorm E.v + E.k * E.C := by
      rw [abs_of_nonneg (mul_nonneg hk.le h0)]
      have := abs_expV_le E z.1 z.2
      nlinarith
theorem int_rec_form (ν : Measure (Belief Θ × A)) [IsProbabilityMeasure ν]
    (hm : ν.map Prod.fst = (ρbar : Measure (Belief Θ))) (q : ℝ) :
    ∫ z, (E.expU z.1 z.2 + (tStat E z + q * (E.C - tStat E z))) ∂ν =
      (1 - q) * E.noTransferValue (ρbar : Measure (Belief Θ)) + q * E.C +
        q * ∫ z, E.expU z.1 z.2 ∂ν := by
  have hsv : ∫ z, E.staticValue z.1 ∂ν = E.noTransferValue (ρbar : Measure (Belief Θ)) := by
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_staticValue E).aestronglyMeasurable, hm]
    rfl
  have iU : Integrable (fun z : Belief Θ × A => E.expU z.1 z.2) ν :=
    intg_bdd ν (measurable_expU E) _ (fun z => abs_expU_le E z.1 z.2)
  have iS : Integrable (fun z : Belief Θ × A => E.staticValue z.1) ν :=
    intg_bdd ν ((measurable_staticValue E).comp measurable_fst) _
      (fun z => abs_staticValue_le E z.1)
  have e : ∀ z : Belief Θ × A, (E.expU z.1 z.2 + (tStat E z + q * (E.C - tStat E z))) =
      ((1 - q) * E.staticValue z.1 + q * E.C) + q * E.expU z.1 z.2 := by
    intro z; unfold tStat; ring
  simp_rw [e]
  rw [integral_add (f := fun z : Belief Θ × A => (1 - q) * E.staticValue z.1 + q * E.C)
      (g := fun z : Belief Θ × A => q * E.expU z.1 z.2)
      ((iS.const_mul _).add (integrable_const _)) (iU.const_mul _),
    integral_add (f := fun z : Belief Θ × A => (1 - q) * E.staticValue z.1)
      (g := fun _ : Belief Θ × A => q * E.C) (iS.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, hsv]
  simp [integral_const_mul]
theorem int_sen_form (ν : Measure (Belief Θ × A)) [IsProbabilityMeasure ν]
    (hm : ν.map Prod.fst = (ρbar : Measure (Belief Θ))) (q : ℝ) :
    ∫ z, (E.expV z.1 z.2 - E.k * (tStat E z + q * (E.C - tStat E z))) ∂ν =
      (-(E.k * (1 - q)) * E.noTransferValue (ρbar : Measure (Belief Θ)) - E.k * q * E.C) +
        ∫ z, E.expV z.1 z.2 ∂ν + (E.k * (1 - q)) * ∫ z, E.expU z.1 z.2 ∂ν := by
  have hsv : ∫ z, E.staticValue z.1 ∂ν = E.noTransferValue (ρbar : Measure (Belief Θ)) := by
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_staticValue E).aestronglyMeasurable, hm]
    rfl
  have iU : Integrable (fun z : Belief Θ × A => E.expU z.1 z.2) ν :=
    intg_bdd ν (measurable_expU E) _ (fun z => abs_expU_le E z.1 z.2)
  have iV : Integrable (fun z : Belief Θ × A => E.expV z.1 z.2) ν :=
    intg_bdd ν (measurable_expV E) _ (fun z => abs_expV_le E z.1 z.2)
  have iS : Integrable (fun z : Belief Θ × A => E.staticValue z.1) ν :=
    intg_bdd ν ((measurable_staticValue E).comp measurable_fst) _
      (fun z => abs_staticValue_le E z.1)
  have e : ∀ z : Belief Θ × A,
      (E.expV z.1 z.2 - E.k * (tStat E z + q * (E.C - tStat E z))) =
      ((E.expV z.1 z.2 + (-(E.k * (1 - q))) * E.staticValue z.1) +
        (E.k * (1 - q)) * E.expU z.1 z.2) + (-(E.k * q * E.C)) := by
    intro z; unfold tStat; ring
  simp_rw [e]
  rw [integral_add (f := fun z : Belief Θ × A => E.expV z.1 z.2 +
        (-(E.k * (1 - q))) * E.staticValue z.1 + (E.k * (1 - q)) * E.expU z.1 z.2)
      (g := fun _ : Belief Θ × A => -(E.k * q * E.C))
      ((iV.add (iS.const_mul _)).add (iU.const_mul _)) (integrable_const _),
    integral_add (f := fun z : Belief Θ × A => E.expV z.1 z.2 +
        (-(E.k * (1 - q))) * E.staticValue z.1)
      (g := fun z : Belief Θ × A => (E.k * (1 - q)) * E.expU z.1 z.2)
      (iV.add (iS.const_mul _)) (iU.const_mul _),
    integral_add (f := fun z : Belief Θ × A => E.expV z.1 z.2)
      (g := fun z : Belief Θ × A => (-(E.k * (1 - q))) * E.staticValue z.1) iV (iS.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, hsv]
  simp
  ring
theorem val_GB (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (hπ : ∀ n h, CouplingOf (σ.experiment n h) ρbar (π n h))
    (c' : Contract E μ₀) (q : ℝ) (m : ℕ) (g h : Hist Θ A S m) (hg : ¬ Deviated g)
    (hh : ¬ Deviated h) (hF : FollowsPB c' (stgGB σ pen π hπm) (tStat E) m g h q) :
    recValueAt c' pen RStrategy.obey m h =
        E.noTransferValue (ρbar : Measure (Belief Θ)) +
          q * (E.C - (E.noTransferValue (ρbar : Measure (Belief Θ)) -
            recValueAt σ pen RStrategy.obey m g + transferValueAt σ pen m g)) ∧
      senValueAt c' pen m h = senValueAt σ pen m g -
        E.k * (E.noTransferValue (ρbar : Measure (Belief Θ)) -
          recValueAt σ pen RStrategy.obey m g) -
        E.k * q * (E.C - (E.noTransferValue (ρbar : Measure (Belief Θ)) -
          recValueAt σ pen RStrategy.obey m g + transferValueAt σ pen m g)) := by
  have h0 := E.δ_pos.le
  have h1 := E.δ_lt_one
  have hP := isProbabilityMeasure_contLaw σ pen RStrategy.obey m g
  set u := E.noTransferValue (ρbar : Measure (Belief Θ)) with hu
  set e : ℕ → ℝ := fun j => ∫ z, E.expU z.1 z.2 ∂(nuK σ pen π hπm m (m + j) g) with he
  set f : ℕ → ℝ := fun j => ∫ z, E.expV z.1 z.2 ∂(nuK σ pen π hπm m (m + j) g) with hf
  set τ : ℕ → ℝ := fun j => ∫ x, transferFlow σ (m + j) x ∂contLaw σ pen RStrategy.obey m g
    with hτ
  have heb : ∀ j, |e j| ≤ supNorm E.u := fun j =>
    abs_int_le_of_bdd _ _ _ (fun z => abs_expU_le E z.1 z.2)
  have hfb : ∀ j, |f j| ≤ supNorm E.v := fun j =>
    abs_int_le_of_bdd _ _ _ (fun z => abs_expV_le E z.1 z.2)
  have htrb : ∀ n (x : Path Θ A S), |transferFlow σ n x| ≤ E.C := fun n x => by
    unfold transferFlow
    rw [abs_le]
    constructor <;> linarith [paidTransfer_nonneg σ n (x.hist n) (x.rec n),
      paidTransfer_le σ n (x.hist n) (x.rec n), C_nonneg E]
  have hτb : ∀ j, |τ j| ≤ E.C := fun j => abs_int_le_of_bdd _ _ _ (htrb (m + j))
  have hUm : ∀ n, Measurable fun x : Path Θ A S => E.expU (x.rec n).post (x.rec n).act :=
    fun n => (measurable_expU E).comp (measurable_postAct.comp (measurable_pathRec n))
  have hVm : ∀ n, Measurable fun x : Path Θ A S => E.expV (x.rec n).post (x.rec n).act :=
    fun n => (measurable_expV E).comp (measurable_postAct.comp (measurable_pathRec n))
  have iU : ∀ n, Integrable (fun x : Path Θ A S => E.expU (x.rec n).post (x.rec n).act)
      (contLaw σ pen RStrategy.obey m g) := fun n =>
    intg_bdd _ (hUm n) _ (fun x => abs_expU_le E _ _)
  have iV : ∀ n, Integrable (fun x : Path Θ A S => E.expV (x.rec n).post (x.rec n).act)
      (contLaw σ pen RStrategy.obey m g) := fun n =>
    intg_bdd _ (hVm n) _ (fun x => abs_expV_le E _ _)
  have iT : ∀ n, Integrable (transferFlow σ n) (contLaw σ pen RStrategy.obey m g) := fun n =>
    intg_bdd _ (measurable_transferFlow σ n) _ (htrb n)
  have hsigU : ∀ j, ∫ x, E.expU (x.rec (m + j)).post (x.rec (m + j)).act
      ∂contLaw σ pen RStrategy.obey m g = e j := fun j =>
    sigma_e ρbar σ pen π hπm hπ E.u E.u_continuous m g hg (m + j) (by omega)
  have hsigV : ∀ j, ∫ x, E.expV (x.rec (m + j)).post (x.rec (m + j)).act
      ∂contLaw σ pen RStrategy.obey m g = f j := fun j =>
    sigma_e ρbar σ pen π hπm hπ E.v E.v_continuous m g hg (m + j) (by omega)
  have hrec : recValueAt c' pen RStrategy.obey m h = ((1 - q) * u + q * E.C) +
      q * ((1 - E.δ) * ∑' j, E.δ ^ j * e j) + 0 * ((1 - E.δ) * ∑' j, E.δ ^ j * e j) := by
    rw [rec_closed σ pen π hπm c' q m g h hF m h (extends_refl h) hh,
      ← tsum_lin E.δ h0 h1 e e _ _ heb heb]
    congr 1
    refine tsum_congr fun j => ?_
    congr 1
    rw [int_rec_form ρbar _ (nu_marg ρbar σ pen π hπm hπ m (m + j) g) q]
    ring
  have hsen : senValueAt c' pen m h = (-(E.k * (1 - q)) * u - E.k * q * E.C) +
      1 * ((1 - E.δ) * ∑' j, E.δ ^ j * f j) +
      (E.k * (1 - q)) * ((1 - E.δ) * ∑' j, E.δ ^ j * e j) := by
    rw [sen_closed σ pen π hπm c' q m g h hF m h (extends_refl h) hh,
      ← tsum_lin E.δ h0 h1 f e _ _ hfb heb]
    congr 1
    refine tsum_congr fun j => ?_
    congr 1
    rw [int_sen_form ρbar _ (nu_marg ρbar σ pen π hπm hπ m (m + j) g) q]
    ring
  have hrσ : recValueAt σ pen RStrategy.obey m g = 0 +
      1 * ((1 - E.δ) * ∑' j, E.δ ^ j * e j) + 1 * ((1 - E.δ) * ∑' j, E.δ ^ j * τ j) := by
    rw [← tsum_lin E.δ h0 h1 e τ _ _ heb hτb]
    unfold recValueAt discounted
    congr 1
    refine tsum_congr fun j => ?_
    congr 1
    have hsplit : ∫ x, receiverFlow σ (m + j) x ∂contLaw σ pen RStrategy.obey m g =
        ∫ x, E.expU (x.rec (m + j)).post (x.rec (m + j)).act
          ∂contLaw σ pen RStrategy.obey m g +
        ∫ x, transferFlow σ (m + j) x ∂contLaw σ pen RStrategy.obey m g :=
      integral_add (iU (m + j)) (iT (m + j))
    rw [hsplit, hsigU j]
    ring
  have hsσ : senValueAt σ pen m g = 0 +
      1 * ((1 - E.δ) * ∑' j, E.δ ^ j * f j) + (-E.k) * ((1 - E.δ) * ∑' j, E.δ ^ j * τ j) := by
    rw [← tsum_lin E.δ h0 h1 f τ _ _ hfb hτb]
    unfold senValueAt discounted
    congr 1
    refine tsum_congr fun j => ?_
    congr 1
    have hsplit : ∫ x, senderFlow σ (m + j) x ∂contLaw σ pen RStrategy.obey m g =
        ∫ x, E.expV (x.rec (m + j)).post (x.rec (m + j)).act
          ∂contLaw σ pen RStrategy.obey m g -
        E.k * ∫ x, transferFlow σ (m + j) x ∂contLaw σ pen RStrategy.obey m g := by
      rw [← integral_const_mul]
      exact integral_sub (iV (m + j)) ((iT (m + j)).const_mul _)
    rw [hsplit, hsigV j]
    ring
  have hT : transferValueAt σ pen m g = (1 - E.δ) * ∑' j, E.δ ^ j * τ j := rfl
  constructor
  · rw [hrec, hrσ, hT]; ring
  · rw [hsen, hrσ, hsσ, hT]; ring
theorem ic_GB (σ : Contract E μ₀) (pen : PenalCode Θ A S) (π : ∀ n, Hist Θ A S n → Cpl Θ)
    (hπm : ∀ n, Measurable (π n)) (hπ : ∀ n h, CouplingOf (σ.experiment n h) ρbar (π n h))
    (c' : Contract E μ₀) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) (g h : Hist Θ A S m)
    (hF : FollowsPB c' (stgGB σ pen π hπm) (tStat E) m g h q)
    (s : ℕ) (hs : Hist Θ A S s) (hext : Extends hs h) (hds : ¬ Deviated hs)
    (ulow : ℝ) (hul : ulow ≤ E.noTransferValue (ρbar : Measure (Belief Θ)))
    (z : Belief Θ × A) (b : A) :
    devVal E (fun _ _ => ulow) s hs z.1 z.2 b ≤ obeyValue c' pen s hs z.1 z.2 := by
  have h0 := E.δ_pos.le
  have h1 := E.δ_lt_one
  set u := E.noTransferValue (ρbar : Measure (Belief Θ)) with hu
  set V := (1 - E.δ) * ∑' j : ℕ, E.δ ^ j *
      ∫ z, (E.expU z.1 z.2 + (tStat E z + q * (E.C - tStat E z)))
        ∂(nuK σ pen π hπm m (s + 1 + j) g) with hV
  have hcont : ∀ y : S × unitInterval,
      recValueAt c' pen RStrategy.obey (s + 1) (hs.append (z.1, z.2, z.2, y.1, y.2)) = V :=
    fun y => rec_closed σ pen π hπm c' q m g h hF (s + 1) _
      (extends_trans (extends_append hs _) hext)
      (by rw [deviated_append]; simp [hds, Rec.recAct, Rec.act])
  have hCu := two_supNorm_le_C E
  have hun := abs_noTransferValue_le E ρbar
  have hVge : u ≤ V := by
    refine tsum_avg_ge E.δ h0 h1 _ (supNorm E.u + E.C) u (fun j => ?_) (fun j => ?_)
    · refine abs_int_le_of_bdd _ _ _ (fun z' => ?_)
      have t0 := tStat_nonneg E z'
      have t1 := tStat_le E z'
      have hU := abs_expU_le E z'.1 z'.2
      rw [abs_le] at hU ⊢
      constructor <;> nlinarith [mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ E.C - tStat E z'),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q) t0]
    · rw [int_rec_form ρbar _ (nu_marg ρbar σ pen π hπm hπ m (s + 1 + j) g) q]
      have he := abs_int_le_of_bdd (nuK σ pen π hπm m (s + 1 + j) g)
        (fun z' : Belief Θ × A => E.expU z'.1 z'.2) _ (fun z' => abs_expU_le E z'.1 z'.2)
      rw [abs_le] at he hun
      nlinarith [mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ E.C +
        ∫ z', E.expU z'.1 z'.2 ∂(nuK σ pen π hπm m (s + 1 + j) g) - u)]
  have hprob : IsProbabilityMeasure ((E.signalKernel z.1).prod (volume : Measure unitInterval)) :=
    inferInstance
  unfold obeyValue devVal
  rw [integral_congr_ae (ae_of_all _ hcont), integral_const, integral_const, (hF s hs hext hds).2 z]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hb := expU_le_staticValue E z.1 b
  have ht : E.expU z.1 z.2 + tStat E z = E.staticValue z.1 := by unfold tStat; ring
  have hq' : 0 ≤ q * (E.C - tStat E z) :=
    mul_nonneg hq0 (by linarith [tStat_le E z])
  have hd1 : 0 ≤ 1 - E.δ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hb hd1, mul_le_mul_of_nonneg_left (hul.trans hVge) h0,
    mul_nonneg hd1 hq']
end Values
end PBGB
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
open PBGB in
theorem exists_PB_GB (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
    (ρbar : ProbabilityMeasure (Belief Θ)) (hbarS : ρbar ∈ Sx)
    (ρlow : ProbabilityMeasure (Belief Θ)) (hlow : IsLeastInformative E Sx ρlow)
    (σ : Contract E μ₀) (π : ∀ n, Hist Θ A Unit n → Cpl Θ) (hπm : ∀ n, Measurable (π n))
    (hπ : ∀ n h, CouplingOf (σ.experiment n h) ρbar (π n h)) :
    ∃ P : PBData E μ₀ σ (constPenal ρlow) (fun _ _ => E.noTransferValue (ρlow : Measure _)),
      P.expP = fun ρ => ρ = (ρbar : Measure (Belief Θ)) := by
  have : Nonempty (Belief Θ) := ⟨μ₀⟩
  have hul : E.noTransferValue (ρlow : Measure (Belief Θ)) ≤
      E.noTransferValue (ρbar : Measure (Belief Θ)) := hlow.2 ρbar hbarS
  refine ⟨{ stg := stgGB σ (constPenal ρlow) π hπm
            stg_markov := fun m s => inferInstance
            tr := tStat E
            tr_meas := measurable_tStat E
            tr_nonneg := tStat_nonneg E
            tr_le := fun z => (tStat_le E z).trans (two_supNorm_le_C E)
            R := fun _ _ => E.noTransferValue (ρbar : Measure (Belief Θ))
            R_meas := fun _ => measurable_const
            bp := ?_
            val := ?_
            ic := ?_
            expP := fun ρ => ρ = (ρbar : Measure (Belief Θ))
            exp := ?_ }, rfl⟩
  · intro m s g h
    rw [show (stgGB σ (constPenal ρlow) π hπm m s (g, h)).map Prod.fst =
        (ρbar : Measure (Belief Θ)) from nu_marg ρbar σ _ π hπm hπ m s g,
      priorAt_iid E μ₀ hiid s h]
    exact (hBP ρbar hbarS).2
  · intro c' m g h q hq0 hq1 hg hh _ hF
    exact val_GB ρbar σ _ π hπm hπ c' q m g h hg hh hF
  · intro c' m g h q hq0 hq1 hg hh hF s hs hext hds
    exact ae_of_all _ fun z b _ =>
      ic_GB ρbar σ _ π hπm hπ c' q hq0 hq1 m g h hF s hs hext hds _ hul z b
  · intro m s g h
    exact nu_marg ρbar σ _ π hπm hπ m s g
end PPA
end PayPersuade


