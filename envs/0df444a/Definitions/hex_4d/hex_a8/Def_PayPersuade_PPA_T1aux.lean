-- Prove2me | Definitions.hex_4d.hex_a8.Def_PayPersuade_PPA_T1aux
-- name    : PayPersuade_PPA_T1aux
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:52:06.352581+00:00
-- url     : https://prove2.me/theorems/4da8c2c4-8da5-5c6e-affa-3e3c82c29124
-- title:
--   Paying and Persuading: Bayes-plausible experiments (Theorem 1 auxiliaries)
-- statement:
--   Facts about the set of Bayes-plausible experiments used in the proof of Theorem 1 of *Paying and Persuading*.
--
--   Let $\mathcal B(\mu_0)$ be the set of $\mu_0$-Bayes-plausible posterior laws.
--
--   1. $\mathcal B(\mu_0)$ is weak-* closed.
--   2. $\mathcal B(\mu_0)$ is a bounded poset whose maximal element is the fully informative experiment $\rho^{FI}$ (the law of $\delta_\theta$, $\theta\sim\mu_0$): every Bayes-plausible $\rho$ is Blackwell dominated by $\rho^{FI}$.
--   3. The uninformative experiment $\delta_{\mu_0}$ is a least-informative element of $\mathcal B(\mu_0)$.
--   4. With i.i.d. states, the constant penal code that runs $\delta_{\mu_0}$ forever coincides with the no-information penal code, and every contract uses only experiments in $\mathcal B(\mu_0)$.
--   5. The one-point signal space is (isomorphic to) a subset of a standard Borel space.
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
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
namespace T1aux
theorem bary_apply' (L : Measure (Belief Θ)) {B : Set Θ} (hB : MeasurableSet B) :
    ((beliefKernel Θ) ∘ₘ L) B = ∫⁻ ν, (ν : Measure Θ) B ∂L := by
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  rfl
theorem measurable_coe_apply' {B : Set Θ} (hB : MeasurableSet B) :
    Measurable fun ν : Belief Θ => (ν : Measure Θ) B :=
  (Measure.measurable_coe hB).comp measurable_subtype_coe
theorem bary_map_diracB (ν : Measure Θ) :
    (beliefKernel Θ) ∘ₘ (ν.map diracB) = ν := by
  ext B hB
  rw [bary_apply' _ hB, lintegral_map (measurable_coe_apply' hB) measurable_diracB]
  have : ∀ θ, ((diracB θ : Belief Θ) : Measure Θ) B = B.indicator 1 θ := fun θ => by
    show (Measure.dirac θ) B = _
    rw [Measure.dirac_apply' _ hB]
  rw [lintegral_congr this, lintegral_indicator_one hB]
theorem bary_int' (L : Measure (Belief Θ)) [IsProbabilityMeasure L] (f : Θ →ᵇ ℝ) :
    ∫ θ, f θ ∂((beliefKernel Θ) ∘ₘ L) = ∫ ν, ∫ θ, f θ ∂(ν : Measure Θ) ∂L := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · simp only [Kernel.const_apply]
    rfl
  · rw [← Measure.comp_eq_comp_const_apply]
    exact (BoundedContinuousFunction.integrable _ f)
end T1aux
theorem bpset_closed (μ₀ : Belief Θ) : WeakStarClosed (BPset μ₀) := by
  intro ρs ρ hmem hconv
  refine ⟨inferInstance, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let G : Belief Θ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun ν => ∫ θ, f θ ∂(ν : Measure Θ),
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction f⟩
  have hG : ∀ ν : Belief Θ, G ν = ∫ θ, f θ ∂(ν : Measure Θ) := fun ν => rfl
  have hn : ∀ n, ∫ ν, G ν ∂(ρs n : Measure (Belief Θ)) = ∫ θ, f θ ∂(μ₀ : Measure Θ) := by
    intro n
    simp_rw [hG]
    rw [← T1aux.bary_int', (hmem n).2]
  have hlim := hconv G
  simp_rw [hn] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [T1aux.bary_int']
  simp_rw [← hG]
  exact this.symm
theorem bpset_poset (μ₀ : Belief Θ) : IsBoundedPosetWith (BPset μ₀) (rhoFI μ₀) := by
  refine ⟨⟨inferInstance, T1aux.bary_map_diracB _⟩, fun ρ hρ => ?_⟩
  refine ⟨(beliefKernel Θ).map diracB, Kernel.IsMarkovKernel.map _ measurable_diracB, ?_, ?_⟩
  · rw [← Measure.map_comp _ _ measurable_diracB, hρ.2]
    rfl
  · refine Eventually.of_forall fun ν => ?_
    rw [Kernel.map_apply _ measurable_diracB]
    exact T1aux.bary_map_diracB _
theorem bpset_BP (μ₀ : Belief Θ) :
    ∀ ρ ∈ BPset μ₀, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀ := fun _ h => h
theorem dirac_leastInformative (E : Env Θ A Unit) (μ₀ : Belief Θ) :
    IsLeastInformative E (BPset μ₀) (diracPM μ₀) := by
  have hd : (beliefKernel Θ) ∘ₘ Measure.dirac μ₀ = (μ₀ : Measure Θ) := by
    rw [Measure.dirac_bind (Kernel.measurable _)]
    rfl
  refine ⟨⟨inferInstance, hd⟩, fun ρ hρ => ?_⟩
  refine noTransferValue_mono E (ρ : Measure (Belief Θ)) (Measure.dirac μ₀) ?_
  refine ⟨Kernel.const _ (ρ : Measure (Belief Θ)), inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_bind (Kernel.measurable _), Kernel.const_apply]
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 (by rw [Kernel.const_apply]; exact hρ.2)
theorem constPenal_dirac (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀) :
    constPenal (A := A) (S := Unit) (diracPM μ₀) = E.noInfoPenal μ₀ := by
  unfold constPenal Env.noInfoPenal
  congr 1
  funext n
  ext1 h
  rw [Kernel.const_apply, Kernel.deterministic_apply, priorAt_iid E μ₀ hiid]
  rfl
theorem usesOnly_bpset (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (c : Contract E μ₀) : UsesOnly (BPset μ₀) c := by
  intro n h
  have hp := isProbabilityMeasure_experiment c n h
  refine ⟨⟨c.experiment n h, hp⟩, ⟨hp, ?_⟩, rfl⟩
  have := c.bayesPlausible n h
  rw [priorAt_iid E μ₀ hiid] at this
  exact this
theorem isSubsetOfStandardBorel_unit : IsSubsetOfStandardBorel Unit :=
  ⟨Unit, inferInstance, inferInstance, id, Function.injective_id, MeasurableSpace.comap_id.symm⟩
end PPA
end PayPersuade


