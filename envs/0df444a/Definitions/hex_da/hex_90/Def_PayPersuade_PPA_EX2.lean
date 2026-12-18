-- Prove2me | Definitions.hex_da.hex_90.Def_PayPersuade_PPA_EX2
-- name    : PayPersuade_PPA_EX2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:52:49.239782+00:00
-- url     : https://prove2.me/theorems/da901d5d-39b2-532e-a1a3-bda183868078
-- title:
--   Paying and Persuading: policy contract of the recursive program
-- statement:
--   The policy contract built from a solution of the recursive program (Appendix B of *Paying and Persuading*), i.i.d. states.
--
--   Given a solution $(V,p^*,w_0)$ of the functional equation over promises $w\in[w_{lo},w_{hi}]$ (see `PayPersuade_PPA_EX1`), the policy contract carries a virtual state (current promise and martingale coupling) realized from the public randomization device, draws the recommendation and the transfer from $p^*(w)$, and moves to the promised continuation $w'$. The proved result (`policy_contract`) states that, for a weak-* closed bounded poset $\mathcal S$ with least-informative element $\underline\rho$, this contract uses only experiments in $\mathcal S$, is obedient under the constant penal code $\underline\rho$, attains Sender value $V(w_0)$, and comes with a measurable family of martingale couplings of its experiments with $\bar\rho$.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Mathlib
import Definitions.hex_8c.hex_d9.Def_PayPersuade_PPA_Defs
import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
import Definitions.hex_9d.hex_f1.Def_PayPersuade_PPA_BelB
import Definitions.hex_c4.hex_31.Def_PayPersuade_PPA_SL
import Definitions.hex_72.hex_57.Def_PayPersuade_PPA_OSD
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace EX2
section G
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
noncomputable def toRealBCF {Z : Type*} [TopologicalSpace Z] (f : Z →ᵇ ℝ≥0) : Z →ᵇ ℝ :=
  ⟨⟨fun x => (f x : ℝ), Continuous.comp' NNReal.continuous_coe f.continuous⟩, f.map_bounded'⟩
@[simp] lemma toRealBCF_apply {Z : Type*} [TopologicalSpace Z] (f : Z →ᵇ ℝ≥0) (x : Z) :
    toRealBCF f x = (f x : ℝ) := rfl
lemma closed_rect_eq (m1 m2 : Measure (X × Y)) [IsFiniteMeasure m1] [IsFiniteMeasure m2]
    (h : ∀ (g : X →ᵇ ℝ) (f : Y →ᵇ ℝ), ∫ z, g z.1 * f z.2 ∂m1 = ∫ z, g z.1 * f z.2 ∂m2)
    {F : Set X} {G : Set Y} (hF : IsClosed F) (hG : IsClosed G) :
    m1 (F ×ˢ G) = m2 (F ×ˢ G) := by
  let fs : ℕ → X × Y →ᵇ ℝ≥0 := fun n =>
    (hF.apprSeq n).compContinuous ⟨Prod.fst, continuous_fst⟩ *
      (hG.apprSeq n).compContinuous ⟨Prod.snd, continuous_snd⟩
  have hbdd : ∀ n z, fs n z ≤ 1 := by
    intro n z
    simp only [fs, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    exact mul_le_one' (HasOuterApproxClosed.apprSeq_apply_le_one hF n _)
      (HasOuterApproxClosed.apprSeq_apply_le_one hG n _)
  have hlim : Tendsto (fun n z => fs n z) atTop (𝓝 (indicator (F ×ˢ G) fun _ => (1 : ℝ≥0))) := by
    rw [tendsto_pi_nhds]
    intro z
    have h1 := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF)) z.1
    have h2 := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hG)) z.2
    have := h1.mul h2
    have e : (indicator (F ×ˢ G) fun _ => (1 : ℝ≥0)) z =
        indicator F (1 : X → ℝ≥0) z.1 * indicator G (1 : Y → ℝ≥0) z.2 := by
      by_cases hz1 : z.1 ∈ F <;> by_cases hz2 : z.2 ∈ G <;>
        simp [Set.indicator_apply, hz1, hz2, Set.mem_prod]
    rw [e]
    exact this
  have hm : MeasurableSet (F ×ˢ G) := hF.measurableSet.prod hG.measurableSet
  have t1 := measure_of_cont_bdd_of_tendsto_indicator m1 hm fs hbdd hlim
  have t2 := measure_of_cont_bdd_of_tendsto_indicator m2 hm fs hbdd hlim
  have heq : ∀ n, ∫⁻ z, (fs n z : ℝ≥0∞) ∂m1 = ∫⁻ z, (fs n z : ℝ≥0∞) ∂m2 := by
    intro n
    have hi : ∀ (m : Measure (X × Y)) [IsFiniteMeasure m],
        ∫⁻ z, (fs n z : ℝ≥0∞) ∂m =
          ENNReal.ofReal (∫ z, toRealBCF (hF.apprSeq n) z.1 * toRealBCF (hG.apprSeq n) z.2 ∂m) := by
      intro m _
      rw [ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        funext z
        simp [fs, ENNReal.ofReal_mul]
      · exact (BoundedContinuousFunction.integrable m
          (((toRealBCF (hF.apprSeq n)).compContinuous ⟨Prod.fst, continuous_fst⟩) *
            ((toRealBCF (hG.apprSeq n)).compContinuous ⟨Prod.snd, continuous_snd⟩)))
      · exact Eventually.of_forall fun z => by
          simp only [toRealBCF_apply, Pi.zero_apply]; positivity
    rw [hi m1, hi m2, h]
  simp_rw [heq] at t1
  exact tendsto_nhds_unique t1 t2
theorem ext_prod_bcf (m1 m2 : Measure (X × Y)) [IsFiniteMeasure m1] [IsFiniteMeasure m2]
    (h : ∀ (g : X →ᵇ ℝ) (f : Y →ᵇ ℝ), ∫ z, g z.1 * f z.2 ∂m1 = ∫ z, g z.1 * f z.2 ∂m2) :
    m1 = m2 := by
  have hX : (‹MeasurableSpace X›) = MeasurableSpace.generateFrom {F | IsClosed F} := by
    rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
  have hY : (‹MeasurableSpace Y›) = MeasurableSpace.generateFrom {F | IsClosed F} := by
    rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed]
  have hspX : IsCountablySpanning {F : Set X | IsClosed F} :=
    ⟨fun _ => univ, fun _ => isClosed_univ, iUnion_const univ⟩
  have hspY : IsCountablySpanning {F : Set Y | IsClosed F} :=
    ⟨fun _ => univ, fun _ => isClosed_univ, iUnion_const univ⟩
  refine ext_of_generate_finite (image2 (· ×ˢ ·) {F : Set X | IsClosed F} {G : Set Y | IsClosed G})
    ?_ (isPiSystem_isClosed.prod isPiSystem_isClosed) ?_ ?_
  · have e := generateFrom_prod_eq (C := {F : Set X | IsClosed F})
      (D := {G : Set Y | IsClosed G}) hspX hspY
    rw [← e]
    show @Prod.instMeasurableSpace X Y _ _ = _
    congr 1
  · rintro _ ⟨F, hF, G, hG, rfl⟩
    exact closed_rect_eq m1 m2 h hF hG
  · rw [← univ_prod_univ]
    exact closed_rect_eq m1 m2 h isClosed_univ isClosed_univ
end G
section G1
variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
theorem ae_nonneg_of_bcf (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℝ) (hf : Measurable f)
    (hfb : ∃ B, ∀ x, |f x| ≤ B)
    (h : ∀ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∫ x, g x * f x ∂ν) : ∀ᵐ x ∂ν, 0 ≤ f x := by
  obtain ⟨B, hB⟩ := hfb
  have hfi : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hB x)
  have hclosed : ∀ F : Set X, IsClosed F → F ⊆ {x | f x < 0} → ν F = 0 := by
    intro F hF hFN
    have hlim : Tendsto (fun n => ∫ x, toRealBCF (hF.apprSeq n) x * f x ∂ν) atTop
        (𝓝 (∫ x, F.indicator f x ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => ?_)
        (integrable_const B) (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · exact ((BoundedContinuousFunction.continuous _).measurable.mul hf).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have h0 : (0 : ℝ) ≤ (hF.apprSeq n x : ℝ) := NNReal.coe_nonneg _
        have h1 : (hF.apprSeq n x : ℝ) ≤ 1 := by
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        simp only [toRealBCF_apply]
        rw [abs_of_nonneg h0]
        calc (hF.apprSeq n x : ℝ) * |f x| ≤ 1 * B :=
              mul_le_mul h1 (hB x) (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      · have h1 := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF)) x
        have h2 : Tendsto (fun n => ((hF.apprSeq n x : ℝ≥0) : ℝ)) atTop
            (𝓝 ((F.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ)) :=
          (NNReal.continuous_coe.tendsto _).comp h1
        have := h2.mul_const (f x)
        have e : F.indicator f x = ((F.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) * f x := by
          by_cases hx : x ∈ F <;> simp [hx]
        rw [e]; exact this
    have hge : 0 ≤ ∫ x, F.indicator f x ∂ν :=
      ge_of_tendsto' hlim fun n => h _ fun x => NNReal.coe_nonneg _
    rw [integral_indicator hF.measurableSet] at hge
    have hneg : ∫ x in F, (-f x) ∂ν = 0 := by
      have hle : ∫ x in F, (-f x) ∂ν ≤ 0 := by rw [integral_neg]; linarith
      have hge' : 0 ≤ ∫ x in F, (-f x) ∂ν :=
        setIntegral_nonneg hF.measurableSet fun x hx => by
          have := hFN hx; simp only [Set.mem_ofPred_eq] at this; linarith
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hF.measurableSet).2 (Eventually.of_forall fun x hx => by
        have := hFN hx; simp only [Set.mem_ofPred_eq] at this; show (0 : ℝ) ≤ -f x; linarith))
      hfi.neg.integrableOn).1 hneg
    rw [EventuallyEq, ae_restrict_iff' hF.measurableSet] at hae
    rw [← Measure.restrict_apply_self, Measure.restrict_apply hF.measurableSet]
    have : ∀ᵐ x ∂ν, x ∉ F := by
      filter_upwards [hae] with x hx hxF
      have h1 := hx hxF
      have h2 := hFN hxF
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, Pi.neg_apply] at h1 h2
      linarith
    rw [Set.inter_self]
    exact measure_eq_zero_iff_ae_notMem.2 this
  have hN : MeasurableSet {x | f x < 0} := measurableSet_lt hf measurable_const
  have hNz : ν {x | f x < 0} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨F, hFN, hFc, hlt⟩ :=
      hN.exists_isClosed_lt_add (measure_ne_top ν _) (ENNReal.coe_ne_zero.2 hε.ne')
    rw [hclosed F hFc hFN, zero_add] at hlt
    rw [zero_add]; exact hlt.le
  rw [ae_iff]
  simpa [not_le] using hNz
end G1
end EX2
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace EX2
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
instance instBorelEX2CplBA : BorelSpace (Cpl Θ × Belief Θ × A) := Prod.borelSpace
section Mart
variable (Sx : Set (ProbabilityMeasure (Belief Θ))) (ρbar : ProbabilityMeasure (Belief Θ))
noncomputable def mfst (π : Cpl Θ) : ProbabilityMeasure (Belief Θ) :=
  π.map continuous_fst.measurable.aemeasurable
noncomputable def msnd (π : Cpl Θ) : ProbabilityMeasure (Belief Θ) :=
  π.map continuous_snd.measurable.aemeasurable
lemma coe_mfst (π : Cpl Θ) :
    (mfst π : Measure (Belief Θ)) = (π : Measure (Belief Θ × Belief Θ)).map Prod.fst := rfl
lemma coe_msnd (π : Cpl Θ) :
    (msnd π : Measure (Belief Θ)) = (π : Measure (Belief Θ × Belief Θ)).map Prod.snd := rfl
noncomputable def intF (f : BoundedContinuousFunction Θ ℝ) : Belief Θ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun μ => ∫ θ, f θ ∂(μ : Measure Θ),
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction f⟩
noncomputable def martTest (g : BoundedContinuousFunction (Belief Θ) ℝ)
    (f : BoundedContinuousFunction Θ ℝ) : Belief Θ × Belief Θ →ᵇ ℝ :=
  g.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    ((intF f).compContinuous ⟨Prod.snd, continuous_snd⟩ -
      (intF f).compContinuous ⟨Prod.fst, continuous_fst⟩)
lemma martTest_apply (g : BoundedContinuousFunction (Belief Θ) ℝ)
    (f : BoundedContinuousFunction Θ ℝ) (p : Belief Θ × Belief Θ) :
    martTest g f p = g p.1 * (∫ θ, f θ ∂(p.2 : Measure Θ) - ∫ θ, f θ ∂(p.1 : Measure Θ)) := rfl
lemma martCpl_iff (π : Cpl Θ) :
    MartCpl Sx ρbar π ↔ mfst π ∈ Sx ∧ msnd π = ρbar ∧
      ∀ g f, ∫ p, martTest g f p ∂(π : Measure (Belief Θ × Belief Θ)) = 0 := by
  constructor
  · rintro ⟨ρ, hρ, h1, h2, h3⟩
    have e : mfst π = ρ := by
      apply Subtype.ext; exact h1
    refine ⟨e ▸ hρ, Subtype.ext h2, fun g f => ?_⟩
    simpa [martTest_apply] using h3 g f
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mfst π, h1, rfl, congrArg Subtype.val h2, fun g f => ?_⟩
    simpa [martTest_apply] using h3 g f
lemma isClosed_Sx (hclosed : WeakStarClosed Sx) : IsClosed Sx := by
  refine IsSeqClosed.isClosed fun ρs ρ hmem htend => ?_
  exact hclosed ρs ρ hmem fun f =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 htend) f
lemma isClosed_martCpl (hclosed : WeakStarClosed Sx) :
    IsClosed {π : Cpl Θ | MartCpl Sx ρbar π} := by
  have e : {π : Cpl Θ | MartCpl Sx ρbar π} =
      (mfst ⁻¹' Sx ∩ msnd ⁻¹' {ρbar}) ∩
        ⋂ g : BoundedContinuousFunction (Belief Θ) ℝ, ⋂ f : BoundedContinuousFunction Θ ℝ,
          {π : Cpl Θ | ∫ p, martTest g f p ∂(π : Measure (Belief Θ × Belief Θ)) = 0} := by
    ext π
    simp only [mem_setOf_eq, martCpl_iff, mem_inter_iff, mem_preimage, mem_singleton_iff,
      mem_iInter]
    tauto
  rw [e]
  refine ((isClosed_Sx Sx hclosed).preimage
    (ProbabilityMeasure.continuous_map continuous_fst)).inter
    (isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_snd)) |>.inter ?_
  refine isClosed_iInter fun g => isClosed_iInter fun f => ?_
  exact isClosed_eq (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _)
    continuous_const
lemma measurableSet_martCpl (hclosed : WeakStarClosed Sx) :
    MeasurableSet {π : Cpl Θ | MartCpl Sx ρbar π} :=
  (isClosed_martCpl Sx ρbar hclosed).measurableSet
noncomputable def piD : Cpl Θ :=
  ρbar.map (f := fun μ : Belief Θ => (μ, μ)) (measurable_id.prodMk measurable_id).aemeasurable
lemma coe_piD : (piD ρbar : Measure (Belief Θ × Belief Θ)) =
    (ρbar : Measure (Belief Θ)).map (fun μ => (μ, μ)) := rfl
lemma martCpl_piD (hbar : IsBoundedPosetWith Sx ρbar) : MartCpl Sx ρbar (piD ρbar) := by
  have hm : Measurable fun μ : Belief Θ => (μ, μ) := measurable_id.prodMk measurable_id
  refine ⟨ρbar, hbar.1, ?_, ?_, fun g f => ?_⟩
  · rw [coe_piD, Measure.map_map measurable_fst hm]; exact Measure.map_id
  · rw [coe_piD, Measure.map_map measurable_snd hm]; exact Measure.map_id
  · rw [coe_piD, integral_map hm.aemeasurable]
    · simp
    · exact ((martTest g f).continuous.measurable).aestronglyMeasurable
open Classical in
noncomputable def cl (π : Cpl Θ) : Cpl Θ := if MartCpl Sx ρbar π then π else piD ρbar
lemma martCpl_cl (hbar : IsBoundedPosetWith Sx ρbar) (π : Cpl Θ) : MartCpl Sx ρbar (cl Sx ρbar π) := by
  unfold cl; split_ifs with h
  · exact h
  · exact martCpl_piD Sx ρbar hbar
lemma cl_of_mart {π : Cpl Θ} (h : MartCpl Sx ρbar π) : cl Sx ρbar π = π := by
  unfold cl; rw [if_pos h]
lemma measurable_cl (hclosed : WeakStarClosed Sx) : Measurable (cl Sx ρbar (Θ := Θ)) := by
  unfold cl
  exact Measurable.ite (measurableSet_martCpl Sx ρbar hclosed) measurable_id measurable_const
lemma couplingOf_of_mart {π : Cpl Θ} (h : MartCpl Sx ρbar π) :
    mfst π ∈ Sx ∧ CouplingOf ((π : Measure (Belief Θ × Belief Θ)).map Prod.fst) ρbar π := by
  obtain ⟨ρ, hρ, h1, h2, h3⟩ := h
  have e : mfst π = ρ := Subtype.ext h1
  exact ⟨e ▸ hρ, rfl, h2, h3⟩
end Mart
lemma intble_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hB x)
lemma meas_kint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (κ : Kernel α β)
    [IsSFiniteKernel κ] {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ y, f x y ∂κ x) :=
  (hf.stronglyMeasurable.integral_kernel_prod_right).measurable
lemma abs_int_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (B : ℝ) (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := B)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  simpa using this
section Kern
variable [Nonempty Θ] {E : Env Θ A Unit} {Sx : Set (ProbabilityMeasure (Belief Θ))}
  {ρbar ρlow : ProbabilityMeasure (Belief Θ)}
instance instNonemptyBeliefEX2 : Nonempty (Belief Θ) :=
  ⟨⟨Measure.dirac (Classical.arbitrary Θ), inferInstance⟩⟩
instance instNonemptyCplEX2 : Nonempty (Cpl Θ) :=
  ⟨⟨Measure.dirac (Classical.arbitrary _), inferInstance⟩⟩
noncomputable def Kp (sol : FESol E Sx ρbar ρlow) : Kernel ℝ (ChoicePt Θ A) where
  toFun w := (sol.pstar w : Measure (ChoicePt Θ A))
  measurable' := measurable_subtype_coe.comp sol.pstar_meas
lemma Kp_apply (sol : FESol E Sx ρbar ρlow) (w : ℝ) :
    Kp sol w = (sol.pstar w : Measure (ChoicePt Θ A)) := rfl
instance instMarkovKp (sol : FESol E Sx ρbar ρlow) : IsMarkovKernel (Kp sol) :=
  ⟨fun w => by rw [Kp_apply]; infer_instance⟩
noncomputable def Ppi (sol : FESol E Sx ρbar ρlow) : Kernel ℝ (Cpl Θ) :=
  (Kp sol).map (fun c => c.1.1)
instance instMarkovPpi (sol : FESol E Sx ρbar ρlow) : IsMarkovKernel (Ppi sol) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)
lemma Ppi_apply (sol : FESol E Sx ρbar ρlow) (w : ℝ) :
    Ppi sol w = (Kp sol w).map (fun c => c.1.1) := Kernel.map_apply _ (by fun_prop) w
noncomputable def Kpm (sol : FESol E Sx ρbar ρlow) : Kernel ℝ ((Cpl Θ × Belief Θ) × A) :=
  (Kp sol).map (fun c => ((c.1.1, c.1.2.1), c.1.2.2))
instance instMarkovKpm (sol : FESol E Sx ρbar ρlow) : IsMarkovKernel (Kpm sol) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)
noncomputable def κa (sol : FESol E Sx ρbar ρlow) : Kernel (ℝ × (Cpl Θ × Belief Θ)) A :=
  (Kpm sol).condKernel
instance instMarkovκa (sol : FESol E Sx ρbar ρlow) : IsMarkovKernel (κa sol) := by
  unfold κa; infer_instance
noncomputable def κ2 (sol : FESol E Sx ρbar ρlow) :
    Kernel (ℝ × (Cpl Θ × Belief Θ × A)) (unitInterval × unitInterval) :=
  (Kp sol).condKernel
instance instMarkovκ2 (sol : FESol E Sx ρbar ρlow) : IsMarkovKernel (κ2 sol) := by
  unfold κ2; infer_instance
noncomputable def fm0 : Kernel (Cpl Θ) (Belief Θ) where
  toFun := fun π : Cpl Θ =>
    ((π : ProbabilityMeasure (Belief Θ × Belief Θ)) : Measure (Belief Θ × Belief Θ)).map Prod.fst
  measurable' := (Measure.measurable_map _ measurable_fst).comp measurable_subtype_coe
instance instMarkovFm0 : IsMarkovKernel (fm0 (Θ := Θ)) :=
  ⟨fun π => by
    show IsProbabilityMeasure (((π : Cpl Θ) : Measure (Belief Θ × Belief Θ)).map Prod.fst)
    exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable⟩
lemma fm0_apply (π : Cpl Θ) : fm0 π = (π : Measure (Belief Θ × Belief Θ)).map Prod.fst := rfl
noncomputable def St (sol : FESol E Sx ρbar ρlow) : Kernel (ℝ × Cpl Θ) (Belief Θ × A) :=
  (fm0.comap Prod.snd measurable_snd) ⊗ₖ
    ((κa sol).comap (fun x : (ℝ × Cpl Θ) × Belief Θ => (x.1.1, (x.1.2, x.2))) (by fun_prop))
instance instMarkovSt (sol : FESol E Sx ρbar ρlow) : IsMarkovKernel (St sol) := by
  unfold St; infer_instance
lemma St_fst (sol : FESol E Sx ρbar ρlow) (x : ℝ × Cpl Θ) :
    (St sol x).map Prod.fst = (x.2 : Measure (Belief Θ × Belief Θ)).map Prod.fst := by
  rw [← Kernel.fst_apply, St, Kernel.fst_compProd]; rfl
lemma integral_St (sol : FESol E Sx ρbar ρlow) (x : ℝ × Cpl Θ) {F : Belief Θ × A → ℝ}
    (hF : Integrable F (St sol x)) :
    ∫ z, F z ∂(St sol x) = ∫ μ, ∫ a, F (μ, a) ∂(κa sol (x.1, (x.2, μ))) ∂(fm0 x.2) := by
  rw [St, ProbabilityTheory.integral_compProd hF]; rfl
noncomputable def tb (sol : FESol E Sx ρbar ρlow) (x : ℝ × (Cpl Θ × Belief Θ × A)) : ℝ :=
  E.C * ∫ xy, (xy.1 : ℝ) ∂(κ2 sol x)
noncomputable def wE (sol : FESol E Sx ρbar ρlow) (x : ℝ × (Cpl Θ × Belief Θ × A)) : ℝ :=
  ∫ xy, wval E ρbar xy.2 ∂(κ2 sol x)
noncomputable def vE (sol : FESol E Sx ρbar ρlow) (x : ℝ × (Cpl Θ × Belief Θ × A)) : ℝ :=
  ∫ xy, sol.V (wval E ρbar xy.2) ∂(κ2 sol x)
noncomputable def HR (sol : FESol E Sx ρbar ρlow) (w : ℝ) (π : Cpl Θ) (z : Belief Θ × A) : ℝ :=
  (1 - E.δ) * (E.expU z.1 z.2 + tb sol (w, (π, z))) + E.δ * wE sol (w, (π, z))
noncomputable def HV (sol : FESol E Sx ρbar ρlow) (w : ℝ) (π : Cpl Θ) (z : Belief Θ × A) : ℝ :=
  (1 - E.δ) * (E.expV z.1 z.2 - E.k * tb sol (w, (π, z))) + E.δ * vE sol (w, (π, z))
noncomputable def Gk (sol : FESol E Sx ρbar ρlow) :
    Kernel (ℝ × (Cpl Θ × Belief Θ × A)) (ℝ × Cpl Θ) :=
  ((κ2 sol).map (fun xy => wval E ρbar xy.2)) ⊗ₖ ((Ppi sol).comap Prod.snd measurable_snd)
instance instMarkovGk (sol : FESol E Sx ρbar ρlow) : IsMarkovKernel (Gk sol) := by
  unfold Gk
  have : IsMarkovKernel ((κ2 sol).map (fun xy => wval E ρbar xy.2)) :=
    Kernel.IsMarkovKernel.map _ (by unfold wval; fun_prop)
  infer_instance
lemma exists_Fs (sol : FESol E Sx ρbar ρlow) : ∃ f : ℝ → unitInterval → Cpl Θ,
    Measurable (Function.uncurry f) ∧ ∀ w, (volume : Measure unitInterval).map (f w) = Ppi sol w :=
  Kernel.exists_measurable_map_eq_unitInterval _
lemma exists_Gs (sol : FESol E Sx ρbar ρlow) :
    ∃ f : ℝ × (Cpl Θ × Belief Θ × A) → unitInterval → ℝ × Cpl Θ,
    Measurable (Function.uncurry f) ∧ ∀ x, (volume : Measure unitInterval).map (f x) = Gk sol x :=
  Kernel.exists_measurable_map_eq_unitInterval _
noncomputable def Fs (sol : FESol E Sx ρbar ρlow) : ℝ → unitInterval → Cpl Θ :=
  (exists_Fs sol).choose
noncomputable def Gs (sol : FESol E Sx ρbar ρlow) :
    ℝ × (Cpl Θ × Belief Θ × A) → unitInterval → ℝ × Cpl Θ :=
  (exists_Gs sol).choose
lemma measurable_Fs (sol : FESol E Sx ρbar ρlow) : Measurable (Function.uncurry (Fs sol)) :=
  (exists_Fs sol).choose_spec.1
lemma map_Fs (sol : FESol E Sx ρbar ρlow) (w : ℝ) :
    (volume : Measure unitInterval).map (Fs sol w) = Ppi sol w :=
  (exists_Fs sol).choose_spec.2 w
lemma measurable_Gs (sol : FESol E Sx ρbar ρlow) : Measurable (Function.uncurry (Gs sol)) :=
  (exists_Gs sol).choose_spec.1
lemma map_Gs (sol : FESol E Sx ρbar ρlow) (x : ℝ × (Cpl Θ × Belief Θ × A)) :
    (volume : Measure unitInterval).map (Gs sol x) = Gk sol x :=
  (exists_Gs sol).choose_spec.2 x
end Kern
end EX2
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace EX2
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
lemma bcf_abs {X : Type*} [TopologicalSpace X] (g : X →ᵇ ℝ) (x : X) : |g x| ≤ ‖g‖ := by
  rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm x
lemma bcf_mul_abs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : X →ᵇ ℝ)
    (f : Y →ᵇ ℝ) (x : X) (y : Y) : |g x * f y| ≤ ‖g‖ * ‖f‖ := by
  rw [abs_mul]; exact mul_le_mul (bcf_abs g x) (bcf_abs f y) (abs_nonneg _) (norm_nonneg _)
lemma meas_kint_at {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel (ℝ × α) β) [IsSFiniteKernel κ] (w : ℝ) {f : α → β → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable (fun x => ∫ y, f x y ∂κ (w, x)) :=
  meas_kint (κ.comap (fun x => (w, x)) (by fun_prop)) hf
lemma abs_wval_le {S : Type*} [MeasurableSpace S] (E : Env Θ A S)
    (ρbar : ProbabilityMeasure (Belief Θ)) (y : unitInterval) :
    |wval E ρbar y| ≤ |wlo E| + |whi E ρbar| := by
  have h0 : (0 : ℝ) ≤ y := y.2.1
  have h1 : (y : ℝ) ≤ 1 := y.2.2
  have e : wval E ρbar y = (1 - y) * wlo E + y * whi E ρbar := by unfold wval; ring
  rw [e]
  calc |(1 - (y : ℝ)) * wlo E + y * whi E ρbar| ≤ |(1 - (y : ℝ)) * wlo E| + |y * whi E ρbar| :=
        abs_add_le _ _
    _ = (1 - y) * |wlo E| + y * |whi E ρbar| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - y), abs_of_nonneg h0]
    _ ≤ |wlo E| + |whi E ρbar| := by
        nlinarith [abs_nonneg (wlo E), abs_nonneg (whi E ρbar)]
lemma measurable_wval {S : Type*} [MeasurableSpace S] (E : Env Θ A S)
    (ρbar : ProbabilityMeasure (Belief Θ)) : Measurable (wval E ρbar) := by
  unfold wval; fun_prop
section PerW
variable [Nonempty Θ] {E : Env Θ A Unit} {Sx : Set (ProbabilityMeasure (Belief Θ))}
  {ρbar ρlow : ProbabilityMeasure (Belief Θ)} (sol : FESol E Sx ρbar ρlow)
lemma int_disint (w : ℝ) {Φ : ChoicePt Θ A → ℝ} (hΦ : Measurable Φ) (B : ℝ)
    (hB : ∀ c, |Φ c| ≤ B) :
    ∫ c, Φ c ∂Kp sol w = ∫ c, (∫ xy, Φ (c.1, xy) ∂κ2 sol (w, c.1)) ∂Kp sol w := by
  have hd : (Kp sol).fst ⊗ₖ κ2 sol = Kp sol := (Kp sol).disintegrate (Kp sol).condKernel
  have hint : Integrable Φ (((Kp sol).fst ⊗ₖ κ2 sol) w) := by
    rw [hd]; exact intble_of_bdd hΦ B hB
  have hm : Measurable fun c1 : Cpl Θ × Belief Θ × A => ∫ xy, Φ (c1, xy) ∂κ2 sol (w, c1) :=
    meas_kint_at (κ2 sol) w (f := fun c1 xy => Φ (c1, xy)) (hΦ.comp (by fun_prop))
  calc ∫ c, Φ c ∂Kp sol w = ∫ c, Φ c ∂(((Kp sol).fst ⊗ₖ κ2 sol) w) := by rw [hd]
    _ = ∫ c1, ∫ xy, Φ (c1, xy) ∂κ2 sol (w, c1) ∂((Kp sol).fst w) :=
        ProbabilityTheory.integral_compProd hint
    _ = _ := by
        rw [Kernel.fst_apply, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
lemma meas_int_fm0 (f : Belief Θ →ᵇ ℝ) : Measurable fun π : Cpl Θ => ∫ μ, f μ ∂(fm0 π) :=
  meas_kint fm0 (f := fun _ μ => f μ) (f.continuous.measurable.comp measurable_snd)
lemma I0 {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) :
    (Kp sol w).map (fun c => (c.1.1, c.1.2.1)) = (Ppi sol w) ⊗ₘ fm0 := by
  have hm : Measurable (fun c : ChoicePt Θ A => (c.1.1, c.1.2.1)) := by fun_prop
  haveI : IsProbabilityMeasure ((Kp sol w).map (fun c : ChoicePt Θ A => (c.1.1, c.1.2.1))) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply ext_prod_bcf
  intro g f
  have hF2 := (sol.feas w hw).2.1 g f
  change ∫ c, g c.1.1 * (f c.1.2.1 - ∫ μ, f μ ∂(fm0 c.1.1)) ∂Kp sol w = 0 at hF2
  have hgf : Integrable (fun c : ChoicePt Θ A => g c.1.1 * f c.1.2.1) (Kp sol w) :=
    intble_of_bdd ((g.continuous.measurable.comp (by fun_prop)).mul
      (f.continuous.measurable.comp (by fun_prop))) _ fun c => bcf_mul_abs g f _ _
  have hgI : Integrable (fun c : ChoicePt Θ A => g c.1.1 * ∫ μ, f μ ∂(fm0 c.1.1)) (Kp sol w) := by
    refine intble_of_bdd ((g.continuous.measurable.comp (by fun_prop)).mul
      ((meas_int_fm0 f).comp (by fun_prop))) (‖g‖ * ‖f‖) fun c => ?_
    rw [abs_mul]
    exact mul_le_mul (bcf_abs g _) (abs_int_le _ fun μ => bcf_abs f μ) (abs_nonneg _)
      (norm_nonneg _)
  simp_rw [mul_sub] at hF2
  rw [integral_sub hgf hgI, sub_eq_zero] at hF2
  have hGm : Measurable fun z : Cpl Θ × Belief Θ => g z.1 * f z.2 :=
    (g.continuous.measurable.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  rw [integral_map hm.aemeasurable hGm.aestronglyMeasurable, hF2]
  rw [Measure.integral_compProd (intble_of_bdd hGm _ fun z => bcf_mul_abs g f _ _)]
  simp_rw [integral_const_mul]
  rw [Ppi_apply, integral_map (by fun_prop)]
  exact ((g.continuous.measurable).mul (meas_int_fm0 f)).aestronglyMeasurable
lemma I1 {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) :
    (Kp sol w).map Prod.fst =
      (Ppi sol w) ⊗ₘ ((St sol).comap (fun π => (w, π)) (by fun_prop)) := by
  haveI : IsProbabilityMeasure ((Kp sol w).map (Prod.fst : ChoicePt Θ A → _)) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  apply ext_prod_bcf
  intro g F
  have hGm : Measurable fun z : Cpl Θ × (Belief Θ × A) => g z.1 * F z.2 :=
    (g.continuous.measurable.comp measurable_fst).mul (F.continuous.measurable.comp measurable_snd)
  have hqm : Measurable fun q : (Cpl Θ × Belief Θ) × A => g q.1.1 * F (q.1.2, q.2) :=
    (g.continuous.measurable.comp (by fun_prop)).mul (F.continuous.measurable.comp (by fun_prop))
  have e1 : ∫ z, g z.1 * F z.2 ∂(Kp sol w).map Prod.fst =
      ∫ q, g q.1.1 * F (q.1.2, q.2) ∂Kpm sol w := by
    rw [integral_map measurable_fst.aemeasurable hGm.aestronglyMeasurable, Kpm,
      Kernel.map_apply _ (by fun_prop)]
    rw [integral_map (by fun_prop : AEMeasurable
      (fun c : ChoicePt Θ A => ((c.1.1, c.1.2.1), c.1.2.2)) (Kp sol w))
      hqm.aestronglyMeasurable]
  have hd : (Kpm sol).fst ⊗ₖ κa sol = Kpm sol := (Kpm sol).disintegrate (Kpm sol).condKernel
  have e2 : ∫ q, g q.1.1 * F (q.1.2, q.2) ∂Kpm sol w =
      ∫ q1, ∫ a, g q1.1 * F (q1.2, a) ∂κa sol (w, q1) ∂(Kpm sol).fst w := by
    have hint : Integrable (fun q : (Cpl Θ × Belief Θ) × A => g q.1.1 * F (q.1.2, q.2))
        (((Kpm sol).fst ⊗ₖ κa sol) w) := by
      rw [hd]; exact intble_of_bdd hqm _ fun q => bcf_mul_abs g F _ _
    have := ProbabilityTheory.integral_compProd hint
    rw [hd] at this
    exact this
  have e3 : (Kpm sol).fst w = (Kp sol w).map (fun c => (c.1.1, c.1.2.1)) := by
    rw [Kernel.fst_apply, Kpm, Kernel.map_apply _ (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hG1 : Measurable fun q1 : Cpl Θ × Belief Θ => ∫ a, g q1.1 * F (q1.2, a) ∂κa sol (w, q1) :=
    meas_kint_at (κa sol) w (f := fun q1 a => g q1.1 * F (q1.2, a)) (hqm.comp (by fun_prop))
  have hG1b : ∀ q1 : Cpl Θ × Belief Θ, |∫ a, g q1.1 * F (q1.2, a) ∂κa sol (w, q1)| ≤ ‖g‖ * ‖F‖ :=
    fun q1 => abs_int_le _ fun a => bcf_mul_abs g F _ _
  rw [e3, I0 sol hw, Measure.integral_compProd (intble_of_bdd hG1 _ hG1b)] at e2
  rw [Measure.integral_compProd (intble_of_bdd hGm _ fun z => bcf_mul_abs g F _ _), e1, e2]
  refine integral_congr_ae (Eventually.of_forall fun π => ?_)
  simp only [Kernel.comap_apply]
  rw [integral_St sol (w, π) (F := fun z => g π * F z) (intble_of_bdd
    ((measurable_const.mul (F.continuous.measurable))) _ fun z => bcf_mul_abs g F _ _)]
lemma int_St {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) {H : Cpl Θ × (Belief Θ × A) → ℝ}
    (hH : Measurable H) (B : ℝ) (hB : ∀ x, |H x| ≤ B) :
    ∫ c, H c.1 ∂Kp sol w = ∫ π, ∫ z, H (π, z) ∂St sol (w, π) ∂Ppi sol w := by
  haveI : IsProbabilityMeasure ((Kp sol w).map (Prod.fst : ChoicePt Θ A → _)) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  rw [← integral_map measurable_fst.aemeasurable hH.aestronglyMeasurable, I1 sol hw,
    Measure.integral_compProd]
  · rfl
  · rw [← I1 sol hw]; exact intble_of_bdd hH B hB
lemma ae_St {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) {P : Cpl Θ × (Belief Θ × A) → Prop}
    (hP : MeasurableSet {x | P x}) (h : ∀ᵐ c ∂Kp sol w, P c.1) :
    ∀ᵐ π ∂Ppi sol w, ∀ᵐ z ∂St sol (w, π), P (π, z) := by
  have h1 : ∀ᵐ x ∂((Ppi sol w) ⊗ₘ ((St sol).comap (fun π => (w, π)) (by fun_prop))), P x := by
    have h0 := (ae_map_iff measurable_fst.aemeasurable hP).2 h
    rwa [I1 sol hw] at h0
  have := Measure.ae_ae_of_ae_compProd h1
  simpa only [Kernel.comap_apply] using this
lemma ae_mart (hclosed : WeakStarClosed Sx) {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) :
    ∀ᵐ π ∂Ppi sol w, MartCpl Sx ρbar π := by
  rw [Ppi_apply]
  exact (ae_map_iff (by fun_prop) (measurableSet_martCpl Sx ρbar hclosed)).2 (sol.feas w hw).1
lemma intx_mem (ν : Measure (unitInterval × unitInterval)) [IsProbabilityMeasure ν] :
    0 ≤ ∫ xy, (xy.1 : ℝ) ∂ν ∧ ∫ xy, (xy.1 : ℝ) ∂ν ≤ 1 := by
  constructor
  · exact integral_nonneg fun xy => xy.1.2.1
  · calc ∫ xy, (xy.1 : ℝ) ∂ν ≤ ∫ _xy, (1 : ℝ) ∂ν :=
          integral_mono (intble_of_bdd (by fun_prop) 1 fun xy => by
            rw [abs_of_nonneg xy.1.2.1]; exact xy.1.2.2) (integrable_const _)
            fun xy => xy.1.2.2
      _ = 1 := by simp
lemma tb_nonneg (x : ℝ × (Cpl Θ × Belief Θ × A)) : 0 ≤ tb sol x :=
  mul_nonneg (C_nonneg E) (intx_mem _).1
lemma tb_le (x : ℝ × (Cpl Θ × Belief Θ × A)) : tb sol x ≤ E.C := by
  unfold tb
  have := intx_mem (κ2 sol x)
  nlinarith [C_nonneg E]
lemma measurable_tb : Measurable (tb sol) :=
  measurable_const.mul (meas_kint (κ2 sol) (f := fun _ xy => (xy.1 : ℝ)) (by fun_prop))
lemma measurable_wE : Measurable (wE sol) :=
  meas_kint (κ2 sol) (f := fun _ xy => wval E ρbar xy.2)
    ((measurable_wval E ρbar).comp (by fun_prop))
lemma measurable_vE : Measurable (vE sol) :=
  meas_kint (κ2 sol) (f := fun _ xy => sol.V (wval E ρbar xy.2))
    (sol.V_meas.comp ((measurable_wval E ρbar).comp (by fun_prop)))
lemma abs_wE_le (x : ℝ × (Cpl Θ × Belief Θ × A)) : |wE sol x| ≤ |wlo E| + |whi E ρbar| :=
  abs_int_le _ fun xy => abs_wval_le E ρbar xy.2
noncomputable def BV : ℝ := sol.V_bdd.choose
lemma abs_V_le (w : ℝ) : |sol.V w| ≤ BV sol := sol.V_bdd.choose_spec w
lemma abs_vE_le (x : ℝ × (Cpl Θ × Belief Θ × A)) : |vE sol x| ≤ BV sol :=
  abs_int_le _ fun xy => abs_V_le sol _
noncomputable def BR (E : Env Θ A Unit) (ρbar : ProbabilityMeasure (Belief Θ)) : ℝ :=
  supNorm E.u + E.C + (|wlo E| + |whi E ρbar|)
lemma conv_abs_le {a X Y bX bY : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hX : |X| ≤ bX) (hY : |Y| ≤ bY) :
    |(1 - a) * X + a * Y| ≤ bX + bY := by
  have h1 : |(1 - a) * X| ≤ bX := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - a)]
    nlinarith [abs_nonneg X]
  have h2 : |a * Y| ≤ bY := by
    rw [abs_mul, abs_of_nonneg ha0]
    nlinarith [abs_nonneg Y]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)
lemma δ_mem (E : Env Θ A Unit) : 0 ≤ E.δ ∧ E.δ ≤ 1 := ⟨E.δ_pos.le, E.δ_lt_one.le⟩
lemma abs_HR_le (w : ℝ) (π : Cpl Θ) (z : Belief Θ × A) : |HR sol w π z| ≤ BR E ρbar := by
  unfold HR BR
  refine conv_abs_le (δ_mem E).1 (δ_mem E).2 ?_ (abs_wE_le sol _)
  have h1 := abs_expU_le E z.1 z.2
  have h2 := tb_nonneg sol (w, (π, z))
  have h3 := tb_le sol (w, (π, z))
  rw [abs_le] at h1 ⊢; constructor <;> linarith
lemma abs_HV_le (w : ℝ) (π : Cpl Θ) (z : Belief Θ × A) :
    |HV sol w π z| ≤ supNorm E.v + E.k * E.C + BV sol := by
  unfold HV
  refine conv_abs_le (δ_mem E).1 (δ_mem E).2 ?_ (abs_vE_le sol _)
  have h1 := abs_expV_le E z.1 z.2
  have h2 := tb_nonneg sol (w, (π, z))
  have h3 := tb_le sol (w, (π, z))
  have hk := E.k_pos
  have h4 : 0 ≤ E.k * tb sol (w, (π, z)) := mul_nonneg hk.le h2
  have h5 : E.k * tb sol (w, (π, z)) ≤ E.k * E.C := mul_le_mul_of_nonneg_left h3 hk.le
  rw [abs_le] at h1 ⊢; constructor <;> linarith
lemma measurable_HR : Measurable fun x : ℝ × (Cpl Θ × Belief Θ × A) => HR sol x.1 x.2.1 x.2.2 := by
  unfold HR
  exact (measurable_const.mul (((measurable_expU E).comp (by fun_prop)).add
    ((measurable_tb sol).comp (by fun_prop)))).add
    (measurable_const.mul ((measurable_wE sol).comp (by fun_prop)))
lemma measurable_HV : Measurable fun x : ℝ × (Cpl Θ × Belief Θ × A) => HV sol x.1 x.2.1 x.2.2 := by
  unfold HV
  exact (measurable_const.mul (((measurable_expV E).comp (by fun_prop)).sub
    (measurable_const.mul ((measurable_tb sol).comp (by fun_prop))))).add
    (measurable_const.mul ((measurable_vE sol).comp (by fun_prop)))
lemma measurable_obeyPay : Measurable (obeyPay E ρbar (Θ := Θ) (A := A)) := by
  unfold obeyPay tval
  exact (measurable_const.mul (((measurable_expU E).comp (by fun_prop)).add
    (measurable_const.mul (by fun_prop)))).add
    (measurable_const.mul ((measurable_wval E ρbar).comp (by fun_prop)))
lemma abs_obeyPay_le (c : ChoicePt Θ A) : |obeyPay E ρbar c| ≤ BR E ρbar := by
  unfold obeyPay BR tval
  refine conv_abs_le (δ_mem E).1 (δ_mem E).2 ?_ (abs_wval_le E ρbar _)
  have h1 := abs_expU_le E c.1.2.1 c.1.2.2
  have h2 : (0 : ℝ) ≤ c.2.1 := c.2.1.2.1
  have h3 : (c.2.1 : ℝ) ≤ 1 := c.2.1.2.2
  have hC := C_nonneg E
  have h4 : 0 ≤ E.C * c.2.1 := mul_nonneg hC h2
  have h5 : E.C * c.2.1 ≤ E.C := by nlinarith
  rw [abs_le] at h1 ⊢; constructor <;> linarith
lemma HR_eq_int (w : ℝ) (π : Cpl Θ) (z : Belief Θ × A) :
    HR sol w π z = ∫ xy, obeyPay E ρbar ((π, z), xy) ∂κ2 sol (w, (π, z)) := by
  have i1 : Integrable (fun xy : unitInterval × unitInterval => (xy.1 : ℝ)) (κ2 sol (w, (π, z))) :=
    intble_of_bdd (by fun_prop) 1 fun xy => by rw [abs_of_nonneg xy.1.2.1]; exact xy.1.2.2
  have i2 : Integrable (fun xy : unitInterval × unitInterval => wval E ρbar xy.2)
      (κ2 sol (w, (π, z))) :=
    intble_of_bdd ((measurable_wval E ρbar).comp (by fun_prop)) _ fun xy => abs_wval_le E ρbar _
  have j1 : Integrable (fun xy : unitInterval × unitInterval =>
      (1 - E.δ) * (E.expU z.1 z.2 + E.C * (xy.1 : ℝ))) (κ2 sol (w, (π, z))) :=
    ((integrable_const _).add (i1.const_mul _)).const_mul _
  have j2 : Integrable (fun xy : unitInterval × unitInterval =>
      E.δ * wval E ρbar xy.2) (κ2 sol (w, (π, z))) := i2.const_mul _
  unfold HR tb wE obeyPay tval
  symm
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const]
  simp
lemma HV_eq_int (w : ℝ) (π : Cpl Θ) (z : Belief Θ × A) :
    HV sol w π z = ∫ xy, ((1 - E.δ) * (E.expV z.1 z.2 - E.k * tval E xy.1) +
      E.δ * sol.V (wval E ρbar xy.2)) ∂κ2 sol (w, (π, z)) := by
  have i1 : Integrable (fun xy : unitInterval × unitInterval => (xy.1 : ℝ)) (κ2 sol (w, (π, z))) :=
    intble_of_bdd (by fun_prop) 1 fun xy => by rw [abs_of_nonneg xy.1.2.1]; exact xy.1.2.2
  have i2 : Integrable (fun xy : unitInterval × unitInterval => sol.V (wval E ρbar xy.2))
      (κ2 sol (w, (π, z))) :=
    intble_of_bdd (sol.V_meas.comp ((measurable_wval E ρbar).comp (by fun_prop))) _
      fun xy => abs_V_le sol _
  have j1 : Integrable (fun xy : unitInterval × unitInterval =>
      (1 - E.δ) * (E.expV z.1 z.2 - E.k * (E.C * (xy.1 : ℝ)))) (κ2 sol (w, (π, z))) :=
    ((integrable_const _).sub ((i1.const_mul _).const_mul _)).const_mul _
  have j2 : Integrable (fun xy : unitInterval × unitInterval =>
      E.δ * sol.V (wval E ρbar xy.2)) (κ2 sol (w, (π, z))) := i2.const_mul _
  unfold HV tb vE tval
  symm
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_sub (integrable_const _) ((i1.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const]
  simp
end PerW
end EX2
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace EX2
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
section Claims
variable [Nonempty Θ] {E : Env Θ A Unit} {Sx : Set (ProbabilityMeasure (Belief Θ))}
  {ρbar ρlow : ProbabilityMeasure (Belief Θ)} (sol : FESol E Sx ρbar ρlow)
noncomputable def Rv (w : ℝ) (π : Cpl Θ) : ℝ := ∫ z, HR sol w π z ∂St sol (w, cl Sx ρbar π)
noncomputable def Vv (w : ℝ) (π : Cpl Θ) : ℝ := ∫ z, HV sol w π z ∂St sol (w, cl Sx ρbar π)
lemma measurable_Rv (hclosed : WeakStarClosed Sx) :
    Measurable fun x : ℝ × Cpl Θ => Rv sol x.1 x.2 :=
  meas_kint ((St sol).comap (fun x : ℝ × Cpl Θ => (x.1, cl Sx ρbar x.2))
      (measurable_fst.prodMk ((measurable_cl Sx ρbar hclosed).comp measurable_snd)))
    (f := fun x z => HR sol x.1 x.2 z) (by
      exact (measurable_HR sol).comp (show Measurable
        (fun p : (ℝ × Cpl Θ) × (Belief Θ × A) => (p.1.1, (p.1.2, p.2))) by fun_prop))
lemma measurable_Vv (hclosed : WeakStarClosed Sx) :
    Measurable fun x : ℝ × Cpl Θ => Vv sol x.1 x.2 :=
  meas_kint ((St sol).comap (fun x : ℝ × Cpl Θ => (x.1, cl Sx ρbar x.2))
      (measurable_fst.prodMk ((measurable_cl Sx ρbar hclosed).comp measurable_snd)))
    (f := fun x z => HV sol x.1 x.2 z) (by
      exact (measurable_HV sol).comp (show Measurable
        (fun p : (ℝ × Cpl Θ) × (Belief Θ × A) => (p.1.1, (p.1.2, p.2))) by fun_prop))
lemma abs_Rv_le (w : ℝ) (π : Cpl Θ) : |Rv sol w π| ≤ BR E ρbar :=
  abs_int_le _ fun z => abs_HR_le sol w π z
lemma abs_Vv_le (w : ℝ) (π : Cpl Θ) : |Vv sol w π| ≤ supNorm E.v + E.k * E.C + BV sol :=
  abs_int_le _ fun z => abs_HV_le sol w π z
lemma claimA (hclosed : WeakStarClosed Sx) {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) :
    w ≤ ∫ π, Rv sol w π ∂Ppi sol w := by
  have hHm : Measurable fun x : Cpl Θ × (Belief Θ × A) => HR sol w x.1 x.2 :=
    (measurable_HR sol).comp (measurable_const.prodMk measurable_id)
  have e1 : ∫ π, Rv sol w π ∂Ppi sol w = ∫ π, ∫ z, HR sol w π z ∂St sol (w, π) ∂Ppi sol w := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mart sol hclosed hw] with π hπ
    simp only [Rv, cl_of_mart Sx ρbar hπ]
  rw [e1, ← int_St sol hw hHm _ fun x => abs_HR_le sol w x.1 x.2]
  have e2 : ∫ c, HR sol w c.1.1 c.1.2 ∂Kp sol w = ∫ c, obeyPay E ρbar c ∂Kp sol w := by
    rw [int_disint sol w (measurable_obeyPay (E := E) (ρbar := ρbar)) _ (abs_obeyPay_le (E := E))]
    exact integral_congr_ae (Eventually.of_forall fun c => HR_eq_int sol w c.1.1 c.1.2)
  rw [e2]
  exact (sol.feas w hw).2.2.2
lemma claimB (hclosed : WeakStarClosed Sx) {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) :
    ∫ π, Vv sol w π ∂Ppi sol w = sol.V w := by
  have hHm : Measurable fun x : Cpl Θ × (Belief Θ × A) => HV sol w x.1 x.2 :=
    (measurable_HV sol).comp (measurable_const.prodMk measurable_id)
  have e1 : ∫ π, Vv sol w π ∂Ppi sol w = ∫ π, ∫ z, HV sol w π z ∂St sol (w, π) ∂Ppi sol w := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mart sol hclosed hw] with π hπ
    simp only [Vv, cl_of_mart Sx ρbar hπ]
  rw [e1, ← int_St sol hw hHm _ fun x => abs_HV_le sol w x.1 x.2]
  have hΦm : Measurable fun c : ChoicePt Θ A => (1 - E.δ) * (E.expV c.1.2.1 c.1.2.2 -
      E.k * tval E c.2.1) + E.δ * sol.V (wval E ρbar c.2.2) := by
    unfold tval
    exact (measurable_const.mul (((measurable_expV E).comp (by fun_prop)).sub
      (measurable_const.mul (measurable_const.mul (by fun_prop))))).add
      (measurable_const.mul (sol.V_meas.comp ((measurable_wval E ρbar).comp (by fun_prop))))
  have hΦb : ∀ c : ChoicePt Θ A, |(1 - E.δ) * (E.expV c.1.2.1 c.1.2.2 -
      E.k * tval E c.2.1) + E.δ * sol.V (wval E ρbar c.2.2)| ≤
        supNorm E.v + E.k * E.C + BV sol := by
    intro c
    refine conv_abs_le (δ_mem E).1 (δ_mem E).2 ?_ (abs_V_le sol _)
    have h1 := abs_expV_le E c.1.2.1 c.1.2.2
    have h2 : (0 : ℝ) ≤ c.2.1 := c.2.1.2.1
    have h3 : (c.2.1 : ℝ) ≤ 1 := c.2.1.2.2
    have hC := C_nonneg E
    have hk := E.k_pos
    have h4 : 0 ≤ E.k * tval E c.2.1 := mul_nonneg hk.le (mul_nonneg hC h2)
    have h5 : E.k * tval E c.2.1 ≤ E.k * E.C := by
      unfold tval; exact mul_le_mul_of_nonneg_left (by nlinarith) hk.le
    rw [abs_le] at h1 ⊢; constructor <;> linarith
  have e2 : ∫ c, HV sol w c.1.1 c.1.2 ∂Kp sol w = objC E ρbar sol.V (sol.pstar w) := by
    unfold objC
    change _ = ∫ c, ((1 - E.δ) * (E.expV c.1.2.1 c.1.2.2 - E.k * tval E c.2.1) +
      E.δ * sol.V (wval E ρbar c.2.2)) ∂Kp sol w
    rw [int_disint sol w hΦm _ hΦb]
    exact integral_congr_ae (Eventually.of_forall fun c => HV_eq_int sol w c.1.1 c.1.2)
  rw [e2]
  exact sol.attain w hw
noncomputable def slack (w : ℝ) (c1 : Cpl Θ × Belief Θ × A) : ℝ :=
  HR sol w c1.1 c1.2 - (1 - E.δ) * E.staticValue c1.2.1 -
    E.δ * E.noTransferValue (ρlow : Measure (Belief Θ))
lemma measurable_slack (w : ℝ) : Measurable (slack sol w) := by
  unfold slack
  exact (((measurable_HR sol).comp (measurable_const.prodMk measurable_id)).sub
    (measurable_const.mul ((measurable_staticValue E).comp (by fun_prop)))).sub measurable_const
lemma claimC (hclosed : WeakStarClosed Sx) {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) :
    ∀ᵐ π ∂Ppi sol w, MartCpl Sx ρbar π ∧ ∀ᵐ z ∂St sol (w, π),
      (1 - E.δ) * E.staticValue z.1 + E.δ * E.noTransferValue (ρlow : Measure (Belief Θ)) ≤
        HR sol w π z := by
  set uL := E.noTransferValue (ρlow : Measure (Belief Θ))
  have hsb : ∀ c1, |slack sol w c1| ≤ BR E ρbar + supNorm E.u + |uL| := by
    intro c1
    unfold slack
    have h1 := abs_HR_le sol w c1.1 c1.2
    have h2 := abs_staticValue_le E c1.2.1
    have hd := δ_mem E
    have h3 : |(1 - E.δ) * E.staticValue c1.2.1| ≤ supNorm E.u := by
      rw [abs_mul, abs_of_nonneg (by linarith [hd.2] : (0 : ℝ) ≤ 1 - E.δ)]
      nlinarith [abs_nonneg (E.staticValue c1.2.1)]
    have h4 : |E.δ * uL| ≤ |uL| := by
      rw [abs_mul, abs_of_nonneg hd.1]; nlinarith [abs_nonneg uL]
    calc |HR sol w c1.1 c1.2 - (1 - E.δ) * E.staticValue c1.2.1 - E.δ * uL|
        ≤ |HR sol w c1.1 c1.2 - (1 - E.δ) * E.staticValue c1.2.1| + |E.δ * uL| := abs_sub _ _
      _ ≤ |HR sol w c1.1 c1.2| + |(1 - E.δ) * E.staticValue c1.2.1| + |E.δ * uL| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  haveI : IsProbabilityMeasure ((Kp sol w).map (Prod.fst : ChoicePt Θ A → _)) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hpos : ∀ᵐ c1 ∂(Kp sol w).map Prod.fst, 0 ≤ slack sol w c1 := by
    refine ae_nonneg_of_bcf _ _ (measurable_slack sol w) ⟨_, hsb⟩ fun g hg => ?_
    have hF3 := (sol.feas w hw).2.2.1 g hg
    change 0 ≤ ∫ c, g c.1 * (obeyPay E ρbar c - (1 - E.δ) * E.staticValue c.1.2.1 -
      E.δ * uL) ∂Kp sol w at hF3
    have hΔm : Measurable fun c : ChoicePt Θ A => g c.1 * (obeyPay E ρbar c -
        (1 - E.δ) * E.staticValue c.1.2.1 - E.δ * uL) :=
      (g.continuous.measurable.comp measurable_fst).mul
        (((measurable_obeyPay (E := E) (ρbar := ρbar)).sub
          (measurable_const.mul ((measurable_staticValue E).comp (by fun_prop)))).sub
          measurable_const)
    have hΔb : ∀ c : ChoicePt Θ A, |g c.1 * (obeyPay E ρbar c -
        (1 - E.δ) * E.staticValue c.1.2.1 - E.δ * uL)| ≤
          ‖g‖ * (BR E ρbar + supNorm E.u + |uL|) := by
      intro c
      rw [abs_mul]
      refine mul_le_mul (bcf_abs g _) ?_ (abs_nonneg _) (norm_nonneg _)
      have h1 := abs_obeyPay_le (E := E) (ρbar := ρbar) c
      have h2 := abs_staticValue_le E c.1.2.1
      have hd := δ_mem E
      have h3 : |(1 - E.δ) * E.staticValue c.1.2.1| ≤ supNorm E.u := by
        rw [abs_mul, abs_of_nonneg (by linarith [hd.2] : (0 : ℝ) ≤ 1 - E.δ)]
        nlinarith [abs_nonneg (E.staticValue c.1.2.1)]
      have h4 : |E.δ * uL| ≤ |uL| := by
        rw [abs_mul, abs_of_nonneg hd.1]; nlinarith [abs_nonneg uL]
      calc |obeyPay E ρbar c - (1 - E.δ) * E.staticValue c.1.2.1 - E.δ * uL|
          ≤ |obeyPay E ρbar c - (1 - E.δ) * E.staticValue c.1.2.1| + |E.δ * uL| := abs_sub _ _
        _ ≤ |obeyPay E ρbar c| + |(1 - E.δ) * E.staticValue c.1.2.1| + |E.δ * uL| := by
            gcongr; exact abs_sub _ _
        _ ≤ _ := by linarith
    rw [int_disint sol w hΔm _ hΔb] at hF3
    rw [integral_map (f := fun x => g x * slack sol w x) measurable_fst.aemeasurable
      ((g.continuous.measurable.mul (measurable_slack sol w)).aestronglyMeasurable)]
    refine hF3.trans_eq (integral_congr_ae (Eventually.of_forall fun c => ?_))
    have hi1 : Integrable (fun xy : unitInterval × unitInterval => obeyPay E ρbar (c.1, xy))
        (κ2 sol (w, c.1)) :=
      intble_of_bdd ((measurable_obeyPay (E := E) (ρbar := ρbar)).comp (by fun_prop)) _
        fun xy => abs_obeyPay_le (E := E) (ρbar := ρbar) _
    have hi2 : Integrable (fun xy : unitInterval × unitInterval => obeyPay E ρbar (c.1, xy) -
        (1 - E.δ) * E.staticValue c.1.2.1) (κ2 sol (w, c.1)) := hi1.sub (integrable_const _)
    simp only
    rw [integral_const_mul, integral_sub hi2 (integrable_const _),
      integral_sub hi1 (integrable_const _), integral_const, integral_const]
    simp only [slack, HR_eq_int sol w c.1.1 c.1.2, probReal_univ, smul_eq_mul, one_mul]
    rfl
  have hpos' : ∀ᵐ c ∂Kp sol w, 0 ≤ slack sol w c.1 :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_le measurable_const
      (measurable_slack sol w))).1 hpos
  have h2 := ae_St sol hw (P := fun x => 0 ≤ slack sol w x)
    (measurableSet_le measurable_const (measurable_slack sol w)) hpos'
  filter_upwards [ae_mart sol hclosed hw, h2] with π hπ hz
  refine ⟨hπ, ?_⟩
  filter_upwards [hz] with z hz
  simp only [slack] at hz
  linarith
end Claims
end EX2
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace EX2
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
def draw (r : Rec Θ A Unit) : unitInterval := r.2.2.2.2
lemma measurable_draw : Measurable (draw (Θ := Θ) (A := A)) := by unfold draw; fun_prop
def trunc {n : ℕ} (h : Hist Θ A Unit (n + 1)) : Hist Θ A Unit n :=
  Preorder.frestrictLe₂ (π := fun _ => Rec Θ A Unit) (Nat.le_succ n) h
lemma measurable_trunc (n : ℕ) : Measurable (trunc (Θ := Θ) (A := A) (n := n)) :=
  Preorder.measurable_frestrictLe₂ (X := fun _ => Rec Θ A Unit) (Nat.le_succ n)
lemma trunc_append {n : ℕ} (h : Hist Θ A Unit n) (r : Rec Θ A Unit) : trunc (h.append r) = h := by
  funext i
  have hi : (i : ℕ) ≤ n := Finset.mem_Iic.1 i.2
  simp [trunc, Preorder.frestrictLe₂, Hist.append, hi]
lemma measurable_last (n : ℕ) : Measurable fun h : Hist Θ A Unit n => h.last :=
  measurable_pi_apply _
lemma wlo_le_whi (E : Env Θ A Unit) (ρbar : ProbabilityMeasure (Belief Θ)) :
    wlo E ≤ whi E ρbar := by
  have h1 := abs_noTransferValue_le E ρbar
  have h2 := C_nonneg E
  unfold wlo whi
  rw [abs_le] at h1
  linarith [h1.1]
noncomputable def clampW (E : Env Θ A Unit) (ρbar : ProbabilityMeasure (Belief Θ)) (w : ℝ) : ℝ :=
  max (wlo E) (min (whi E ρbar) w)
lemma clampW_mem (E : Env Θ A Unit) (ρbar : ProbabilityMeasure (Belief Θ)) (w : ℝ) :
    clampW E ρbar w ∈ Icc (wlo E) (whi E ρbar) :=
  ⟨le_max_left _ _, max_le (wlo_le_whi E ρbar) (min_le_left _ _)⟩
lemma clampW_of_mem {E : Env Θ A Unit} {ρbar : ProbabilityMeasure (Belief Θ)} {w : ℝ}
    (hw : w ∈ Icc (wlo E) (whi E ρbar)) : clampW E ρbar w = w := by
  unfold clampW; rw [min_eq_right hw.2, max_eq_right hw.1]
lemma measurable_clampW (E : Env Θ A Unit) (ρbar : ProbabilityMeasure (Belief Θ)) :
    Measurable (clampW E ρbar) := by unfold clampW; fun_prop
lemma wval_mem (E : Env Θ A Unit) (ρbar : ProbabilityMeasure (Belief Θ)) (y : unitInterval) :
    wval E ρbar y ∈ Icc (wlo E) (whi E ρbar) := by
  have h := wlo_le_whi E ρbar
  have h0 : (0 : ℝ) ≤ y := y.2.1
  have h1 : (y : ℝ) ≤ 1 := y.2.2
  unfold wval
  constructor <;> nlinarith
section VS
variable [Nonempty Θ] {E : Env Θ A Unit} {Sx : Set (ProbabilityMeasure (Belief Θ))}
  {ρbar ρlow : ProbabilityMeasure (Belief Θ)} (sol : FESol E Sx ρbar ρlow)
noncomputable def nx (x : ℝ × (Cpl Θ × Belief Θ × A)) (ω : unitInterval) : ℝ × Cpl Θ :=
  (clampW E ρbar (Gs sol x ω).1, (Gs sol x ω).2)
lemma measurable_nx : Measurable (Function.uncurry (nx sol)) := by
  unfold nx
  exact ((measurable_clampW E ρbar).comp (measurable_fst.comp (measurable_Gs sol))).prodMk
    (measurable_snd.comp (measurable_Gs sol))
noncomputable def vs : (n : ℕ) → Hist Θ A Unit n → ℝ × Cpl Θ
  | 0, h => (sol.w0, Fs sol sol.w0 (draw h.last))
  | n + 1, h => nx sol ((vs n (trunc h)).1, ((vs n (trunc h)).2, (h.last).1, (h.last).2.1))
      (draw h.last)
lemma measurable_vs : ∀ n, Measurable (vs sol (Θ := Θ) (A := A) n)
  | 0 => by
      show Measurable fun h : Hist Θ A Unit 0 => (sol.w0, Fs sol sol.w0 (draw h.last))
      exact measurable_const.prodMk ((measurable_Fs sol).comp
        (measurable_const.prodMk (measurable_draw.comp (measurable_last 0))))
  | n + 1 => by
      have ih := measurable_vs n
      show Measurable fun h : Hist Θ A Unit (n + 1) =>
        nx sol ((vs sol n (trunc h)).1, ((vs sol n (trunc h)).2, (h.last).1, (h.last).2.1))
          (draw h.last)
      have h1 : Measurable fun h : Hist Θ A Unit (n + 1) => vs sol n (trunc h) :=
        ih.comp (measurable_trunc n)
      have h2 := measurable_last (Θ := Θ) (A := A) (n + 1)
      exact (measurable_nx sol).comp ((h1.fst.prodMk (h1.snd.prodMk
        ((measurable_fst.comp h2).prodMk (measurable_fst.comp (measurable_snd.comp h2))))).prodMk
        (measurable_draw.comp h2))
lemma vs_append {n : ℕ} (h : Hist Θ A Unit n) (r : Rec Θ A Unit) :
    vs sol (n + 1) (h.append r) = nx sol ((vs sol n h).1, ((vs sol n h).2, r.1, r.2.1)) (draw r) := by
  show nx sol ((vs sol n (trunc (h.append r))).1, ((vs sol n (trunc (h.append r))).2,
    ((h.append r).last).1, ((h.append r).last).2.1)) (draw (h.append r).last) = _
  rw [trunc_append, append_last]
lemma vs_mem : ∀ n (h : Hist Θ A Unit n), (vs sol n h).1 ∈ Icc (wlo E) (whi E ρbar)
  | 0, h => sol.w0_mem
  | n + 1, h => clampW_mem E ρbar _
lemma int_nx (x : ℝ × (Cpl Θ × Belief Θ × A)) {F : ℝ × Cpl Θ → ℝ} (hF : Measurable F) (B : ℝ)
    (hB : ∀ p, |F p| ≤ B) :
    ∫ ω, F (nx sol x ω) = ∫ xy, ∫ π', F (wval E ρbar xy.2, π') ∂Ppi sol (wval E ρbar xy.2)
      ∂κ2 sol x := by
  have hFc : Measurable fun p : ℝ × Cpl Θ => F (clampW E ρbar p.1, p.2) :=
    hF.comp (((measurable_clampW E ρbar).comp measurable_fst).prodMk measurable_snd)
  have e1 : ∫ ω, F (nx sol x ω) = ∫ p, F (clampW E ρbar p.1, p.2) ∂Gk sol x := by
    have hGx : Measurable (Gs sol x) := (measurable_Gs sol).comp (measurable_const.prodMk measurable_id)
    rw [← map_Gs sol x, integral_map hGx.aemeasurable hFc.aestronglyMeasurable]
    rfl
  rw [e1, Gk, ProbabilityTheory.integral_compProd (intble_of_bdd hFc B fun p => hB _)]
  have hinner : Measurable fun y : ℝ => ∫ π', F (clampW E ρbar y, π') ∂Ppi sol y :=
    meas_kint (Ppi sol) (f := fun y π' => F (clampW E ρbar y, π')) (hFc.comp measurable_id)
  simp only [Kernel.comap_apply]
  rw [Kernel.map_apply _ (by unfold wval; fun_prop),
    integral_map (by unfold wval; fun_prop) hinner.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun xy => ?_)
  simp only [clampW_of_mem (wval_mem E ρbar xy.2)]
lemma ae_nx (x : ℝ × (Cpl Θ × Belief Θ × A)) {Q : Set (ℝ × Cpl Θ)} (hQ : MeasurableSet Q)
    (h : ∀ w ∈ Icc (wlo E) (whi E ρbar), ∀ᵐ π ∂Ppi sol w, (w, π) ∈ Q) :
    ∀ᵐ ω ∂(volume : Measure unitInterval), nx sol x ω ∈ Q := by
  have hm : Measurable (Qᶜ.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hQ.compl
  have hb : ∀ p, |Qᶜ.indicator (fun _ => (1 : ℝ)) p| ≤ 1 := by
    intro p; by_cases hp : p ∈ Qᶜ <;> simp [hp]
  have h0 := int_nx sol x hm 1 hb
  have hz : ∫ ω, Qᶜ.indicator (fun _ => (1 : ℝ)) (nx sol x ω) = 0 := by
    rw [h0]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun xy => ?_)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h _ (wval_mem E ρbar xy.2)] with π hπ
    simp [hπ]
  have hcm : Measurable fun ω => Qᶜ.indicator (fun _ => (1 : ℝ)) (nx sol x ω) :=
    hm.comp ((measurable_nx sol).comp (measurable_const.prodMk measurable_id))
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => by
      by_cases hp : nx sol x ω ∈ Qᶜ <;> simp [hp])
    (intble_of_bdd hcm 1 fun ω => hb _)).1 hz
  filter_upwards [hae] with ω hω
  by_contra hc
  have : nx sol x ω ∈ Qᶜ := hc
  simp [this] at hω
end VS
end EX2
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace EX2
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
lemma signalKernel_unit (E : Env Θ A Unit) (μ : Belief Θ) :
    E.signalKernel μ = Measure.dirac () := by
  ext s hs
  by_cases h : () ∈ s
  · have : s = univ := eq_univ_of_forall fun u => by cases u; exact h
    simp [this]
  · have : s = ∅ := eq_empty_of_forall_notMem fun u hu => by cases u; exact h hu
    simp [this]
lemma int_sv (E : Env Θ A Unit) (μ : Belief Θ) (f : Unit × unitInterval → ℝ) :
    ∫ y, f y ∂((E.signalKernel μ).prod (volume : Measure unitInterval)) =
      ∫ ω, f ((), ω) ∂(volume : Measure unitInterval) := by
  rw [signalKernel_unit, Measure.dirac_prod]
  have hm : MeasurableEmbedding (Prod.mk () : unitInterval → Unit × unitInterval) :=
    measurableEmbedding_prodMk_left ()
  rw [hm.integral_map]
section Contract
variable [Nonempty Θ] {E : Env Θ A Unit} {μ₀ : Belief Θ} {Sx : Set (ProbabilityMeasure (Belief Θ))}
  {ρbar ρlow : ProbabilityMeasure (Belief Θ)} (sol : FESol E Sx ρbar ρlow)
  (hiid : E.IsIID μ₀) (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
  (hbar : IsBoundedPosetWith Sx ρbar) (hclosed : WeakStarClosed Sx)
include hclosed in
lemma measurable_vsc (n : ℕ) :
    Measurable fun h : Hist Θ A Unit n => ((vs sol n h).1, cl Sx ρbar (vs sol n h).2) :=
  (measurable_vs sol n).fst.prodMk ((measurable_cl Sx ρbar hclosed).comp (measurable_vs sol n).snd)
include hiid hBP hbar hclosed in
noncomputable def pc : Contract E μ₀ where
  stage n := (St sol).comap (fun h => ((vs sol n h).1, cl Sx ρbar (vs sol n h).2))
    (measurable_vsc sol hclosed n)
  stage_markov n := inferInstance
  bayesPlausible n h := by
    rw [Kernel.comap_apply, St_fst, priorAt_iid E μ₀ hiid]
    exact (hBP _ (couplingOf_of_mart Sx ρbar (martCpl_cl Sx ρbar hbar _)).1).2
  transfer n x := tb sol ((vs sol n x.1).1, ((vs sol n x.1).2, x.2.1, x.2.2))
  transfer_measurable n := (measurable_tb sol).comp
    (((measurable_vs sol n).fst.comp measurable_fst).prodMk
      (((measurable_vs sol n).snd.comp measurable_fst).prodMk measurable_snd))
  transfer_nonneg n x := tb_nonneg sol _
  transfer_le n x := tb_le sol _
include hiid hBP hbar hclosed in
lemma pc_stage (n : ℕ) (h : Hist Θ A Unit n) :
    (pc sol hiid hBP hbar hclosed).stage n h = St sol ((vs sol n h).1, cl Sx ρbar (vs sol n h).2) :=
  rfl
include hiid hBP hbar hclosed in
lemma pc_transfer (n : ℕ) (h : Hist Θ A Unit n) (μ : Belief Θ) (a : A) :
    (pc sol hiid hBP hbar hclosed).transfer n (h, μ, a) = tb sol ((vs sol n h).1, ((vs sol n h).2, μ, a)) :=
  rfl
lemma not_dev_append {n : ℕ} {h : Hist Θ A Unit n} (hd : ¬ Deviated h) (μ : Belief Θ) (a : A)
    (y : Unit × unitInterval) : ¬ Deviated (h.append (μ, a, a, y.1, y.2)) := by
  rw [deviated_append]
  push Not
  exact ⟨hd, rfl⟩
include hiid hBP hbar hclosed in
lemma rv_le_aux (k : ℕ) : ∀ n (h : Hist Θ A Unit n), ¬ Deviated h →
    Rv sol (vs sol n h).1 (vs sol n h).2 -
      recValueAt (pc sol hiid hBP hbar hclosed) (constPenal ρlow) RStrategy.obey n h ≤
        E.δ ^ k * (BR E ρbar + (supNorm E.u + E.C)) := by
  set c := pc sol hiid hBP hbar hclosed
  set pen : PenalCode Θ A Unit := constPenal ρlow
  induction k with
  | zero =>
    intro n h hd
    have h1 := abs_Rv_le sol (vs sol n h).1 (vs sol n h).2
    have h2 := abs_recValueAt_le c pen RStrategy.obey n h
    rw [abs_le] at h1 h2
    simp only [pow_zero, one_mul]
    linarith
  | succ k ih =>
    intro n h hd
    set w := (vs sol n h).1
    set π := (vs sol n h).2
    set M := BR E ρbar + (supNorm E.u + E.C)
    have hδ := δ_mem E
    have hδk : 0 ≤ E.δ ^ k := pow_nonneg hδ.1 k
    have hob : ∀ z : Belief Θ × A, HR sol w π z - E.δ ^ (k + 1) * M ≤
        obeyValue c pen n h z.1 z.2 := by
      intro z
      set x : ℝ × (Cpl Θ × Belief Θ × A) := (w, (π, z.1, z.2))
      have hU : Measurable fun ω : unitInterval =>
          recValueAt c pen RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, (), ω)) :=
        (measurable_recValueAt c pen RStrategy.obey (n + 1)).comp
          ((measurable_append n).comp (measurable_const.prodMk (by fun_prop)))
      have hR : Measurable fun ω : unitInterval => Rv sol (nx sol x ω).1 (nx sol x ω).2 :=
        (measurable_Rv sol hclosed).comp ((measurable_nx sol).comp
          (measurable_const.prodMk measurable_id))
      have hstep : ∀ ω : unitInterval, Rv sol (nx sol x ω).1 (nx sol x ω).2 - E.δ ^ k * M ≤
          recValueAt c pen RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, (), ω)) := by
        intro ω
        have := ih (n + 1) (h.append (z.1, z.2, z.2, (), ω)) (not_dev_append hd z.1 z.2 ((), ω))
        rw [show vs sol (n + 1) (h.append (z.1, z.2, z.2, (), ω)) = nx sol x ω from by
          rw [vs_append]; rfl] at this
        linarith
      have hint : ∫ ω, Rv sol (nx sol x ω).1 (nx sol x ω).2 =
          ∫ xy, ∫ π', Rv sol (wval E ρbar xy.2) π' ∂Ppi sol (wval E ρbar xy.2) ∂κ2 sol x :=
        int_nx sol x (F := fun p => Rv sol p.1 p.2) (measurable_Rv sol hclosed) _
          fun p => abs_Rv_le sol p.1 p.2
      have hA : wE sol x ≤ ∫ ω, Rv sol (nx sol x ω).1 (nx sol x ω).2 := by
        rw [hint, wE]
        refine integral_mono (intble_of_bdd ((measurable_wval E ρbar).comp (by fun_prop)) _
          fun xy => abs_wval_le E ρbar _) ?_ fun xy => claimA sol hclosed (wval_mem E ρbar xy.2)
        exact intble_of_bdd (meas_kint (Ppi sol) (f := fun y π' => Rv sol y π')
            (measurable_Rv sol hclosed) |>.comp ((measurable_wval E ρbar).comp measurable_snd)) _
          fun xy => abs_int_le _ fun π' => abs_Rv_le sol _ π'
      have hmono : (∫ ω, Rv sol (nx sol x ω).1 (nx sol x ω).2) - E.δ ^ k * M ≤
          ∫ ω, recValueAt c pen RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, (), ω)) := by
        have i1 : Integrable (fun ω => Rv sol (nx sol x ω).1 (nx sol x ω).2 - E.δ ^ k * M)
            (volume : Measure unitInterval) :=
          (intble_of_bdd hR _ fun ω => abs_Rv_le sol _ _).sub (integrable_const (E.δ ^ k * M))
        have := integral_mono i1
          (intble_of_bdd hU _ fun ω => abs_recValueAt_le c pen _ _ _) hstep
        rw [integral_sub (intble_of_bdd hR _ fun ω => abs_Rv_le sol _ _) (integrable_const _),
          integral_const] at this
        simp only [probReal_univ, one_smul, smul_eq_mul, one_mul] at this
        linarith
      unfold obeyValue
      rw [int_sv E z.1 (fun y => recValueAt c pen RStrategy.obey (n + 1)
        (h.append (z.1, z.2, z.2, y.1, y.2)))]
      rw [pc_transfer]
      unfold HR
      have : E.δ * (wE sol x - E.δ ^ k * M) ≤ E.δ * ∫ ω, recValueAt c pen RStrategy.obey (n + 1)
          (h.append (z.1, z.2, z.2, (), ω)) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ.1
      rw [pow_succ]
      nlinarith
    have hd' := hd
    rw [recValueAt_obey_eq c pen n h hd, pc_stage]
    have hOm : Measurable fun z : Belief Θ × A => obeyValue c pen n h z.1 z.2 :=
      (measurable_obeyValue c pen n).comp (measurable_const.prodMk measurable_id)
    have hOb : ∀ z : Belief Θ × A, |obeyValue c pen n h z.1 z.2| ≤
        (supNorm E.u + E.C) + (supNorm E.u + E.C) := by
      intro z
      unfold obeyValue
      refine conv_abs_le hδ.1 hδ.2 ?_ (abs_int_le _ fun y => abs_recValueAt_le c pen _ _ _)
      have h1 := abs_expU_le E z.1 z.2
      have h2 := c.transfer_nonneg n (h, z.1, z.2)
      have h3 := c.transfer_le n (h, z.1, z.2)
      rw [abs_le] at h1 ⊢; constructor <;> linarith
    have hHm : Measurable fun z : Belief Θ × A => HR sol w π z :=
      (measurable_HR sol).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have i1 : Integrable (fun z => HR sol w π z - E.δ ^ (k + 1) * M) (St sol (w, cl Sx ρbar π)) :=
      (intble_of_bdd hHm _ fun z => abs_HR_le sol w π z).sub (integrable_const (E.δ ^ (k+1) * M))
    have := integral_mono i1 (intble_of_bdd hOm _ hOb) hob
    rw [integral_sub (intble_of_bdd hHm _ fun z => abs_HR_le sol w π z) (integrable_const _),
      integral_const] at this
    simp only [probReal_univ, one_smul, smul_eq_mul, one_mul] at this
    show Rv sol w π - _ ≤ _
    unfold Rv
    linarith
end Contract
end EX2
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace EX2
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
section Contract
variable [Nonempty Θ] {E : Env Θ A Unit} {μ₀ : Belief Θ} {Sx : Set (ProbabilityMeasure (Belief Θ))}
  {ρbar ρlow : ProbabilityMeasure (Belief Θ)} (sol : FESol E Sx ρbar ρlow)
  (hiid : E.IsIID μ₀) (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
  (hbar : IsBoundedPosetWith Sx ρbar) (hclosed : WeakStarClosed Sx)
include hiid hBP hbar hclosed
lemma rv_le (n : ℕ) (h : Hist Θ A Unit n) (hd : ¬ Deviated h) :
    Rv sol (vs sol n h).1 (vs sol n h).2 ≤
      recValueAt (pc sol hiid hBP hbar hclosed) (constPenal ρlow) RStrategy.obey n h := by
  have hδ := δ_mem E
  have hlim : Tendsto (fun k => E.δ ^ k * (BR E ρbar + (supNorm E.u + E.C))) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1 E.δ_lt_one
    simpa using this.mul_const (BR E ρbar + (supNorm E.u + E.C))
  have : Rv sol (vs sol n h).1 (vs sol n h).2 -
      recValueAt (pc sol hiid hBP hbar hclosed) (constPenal ρlow) RStrategy.obey n h ≤ 0 :=
    ge_of_tendsto' hlim fun k => rv_le_aux sol hiid hBP hbar hclosed k n h hd
  linarith
lemma sv_aux (k : ℕ) : ∀ n (h : Hist Θ A Unit n), ¬ Deviated h →
    |senValueAt (pc sol hiid hBP hbar hclosed) (constPenal ρlow) n h -
      Vv sol (vs sol n h).1 (vs sol n h).2| ≤
        E.δ ^ k * ((supNorm E.v + E.k * E.C) + (supNorm E.v + E.k * E.C + BV sol)) := by
  set c := pc sol hiid hBP hbar hclosed
  set pen : PenalCode Θ A Unit := constPenal ρlow
  set M := (supNorm E.v + E.k * E.C) + (supNorm E.v + E.k * E.C + BV sol)
  have hδ := δ_mem E
  induction k with
  | zero =>
    intro n h hd
    have h1 := abs_senValueAt_le c pen n h
    have h2 := abs_Vv_le sol (vs sol n h).1 (vs sol n h).2
    simp only [pow_zero, one_mul]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  | succ k ih =>
    intro n h hd
    set w := (vs sol n h).1
    set π := (vs sol n h).2
    have hδk : 0 ≤ E.δ ^ k := pow_nonneg hδ.1 k
    have hpt : ∀ z : Belief Θ × A, |senObey c pen n h z.1 z.2 - HV sol w π z| ≤
        E.δ ^ (k + 1) * M := by
      intro z
      set x : ℝ × (Cpl Θ × Belief Θ × A) := (w, (π, z.1, z.2))
      have hS : Measurable fun ω : unitInterval =>
          senValueAt c pen (n + 1) (h.append (z.1, z.2, z.2, (), ω)) :=
        (measurable_senValueAt c pen (n + 1)).comp
          ((measurable_append n).comp (measurable_const.prodMk (by fun_prop)))
      have hV : Measurable fun ω : unitInterval => Vv sol (nx sol x ω).1 (nx sol x ω).2 :=
        (measurable_Vv sol hclosed).comp ((measurable_nx sol).comp
          (measurable_const.prodMk measurable_id))
      have hvE : vE sol x = ∫ ω, Vv sol (nx sol x ω).1 (nx sol x ω).2 := by
        rw [int_nx sol x (F := fun p => Vv sol p.1 p.2) (measurable_Vv sol hclosed) _
          fun p => abs_Vv_le sol p.1 p.2, vE]
        refine integral_congr_ae (Eventually.of_forall fun xy => ?_)
        exact (claimB sol hclosed (wval_mem E ρbar xy.2)).symm
      have hdiff : ∀ ω : unitInterval,
          |senValueAt c pen (n + 1) (h.append (z.1, z.2, z.2, (), ω)) -
            Vv sol (nx sol x ω).1 (nx sol x ω).2| ≤ E.δ ^ k * M := by
        intro ω
        have := ih (n + 1) (h.append (z.1, z.2, z.2, (), ω)) (not_dev_append hd z.1 z.2 ((), ω))
        rwa [show vs sol (n + 1) (h.append (z.1, z.2, z.2, (), ω)) = nx sol x ω from by
          rw [vs_append]; rfl] at this
      have hI : |(∫ ω, senValueAt c pen (n + 1) (h.append (z.1, z.2, z.2, (), ω))) -
          ∫ ω, Vv sol (nx sol x ω).1 (nx sol x ω).2| ≤ E.δ ^ k * M := by
        rw [← integral_sub (intble_of_bdd hS _ fun ω => abs_senValueAt_le c pen _ _)
          (intble_of_bdd hV _ fun ω => abs_Vv_le sol _ _)]
        exact abs_int_le _ hdiff
      unfold senObey HV
      rw [int_sv E z.1 (fun y => senValueAt c pen (n + 1) (h.append (z.1, z.2, z.2, y.1, y.2))),
        pc_transfer, hvE]
      have e : (1 - E.δ) * (E.expV z.1 z.2 - E.k * tb sol (w, π, z.1, z.2)) +
            E.δ * (∫ ω, senValueAt c pen (n + 1) (h.append (z.1, z.2, z.2, (), ω))) -
          ((1 - E.δ) * (E.expV z.1 z.2 - E.k * tb sol (w, π, z)) +
            E.δ * ∫ ω, Vv sol (nx sol x ω).1 (nx sol x ω).2) =
          E.δ * ((∫ ω, senValueAt c pen (n + 1) (h.append (z.1, z.2, z.2, (), ω))) -
            ∫ ω, Vv sol (nx sol x ω).1 (nx sol x ω).2) := by ring
      rw [e, abs_mul, abs_of_nonneg hδ.1, pow_succ]
      calc E.δ * |(∫ ω, senValueAt c pen (n + 1) (h.append (z.1, z.2, z.2, (), ω))) -
            ∫ ω, Vv sol (nx sol x ω).1 (nx sol x ω).2| ≤ E.δ * (E.δ ^ k * M) :=
            mul_le_mul_of_nonneg_left hI hδ.1
        _ = E.δ ^ k * E.δ * M := by ring
    rw [senValueAt_eq c pen n h hd, pc_stage]
    show |_ - ∫ z, HV sol w π z ∂St sol (w, cl Sx ρbar π)| ≤ _
    have hOm : Measurable fun z : Belief Θ × A => senObey c pen n h z.1 z.2 :=
      (measurable_senObey c pen n).comp (measurable_const.prodMk measurable_id)
    have hOb : ∀ z : Belief Θ × A, |senObey c pen n h z.1 z.2| ≤
        (supNorm E.v + E.k * E.C) + (supNorm E.v + E.k * E.C) := by
      intro z
      unfold senObey
      refine conv_abs_le hδ.1 hδ.2 ?_ (abs_int_le _ fun y => abs_senValueAt_le c pen _ _)
      have h1 := abs_expV_le E z.1 z.2
      have h2 := c.transfer_nonneg n (h, z.1, z.2)
      have h3 := c.transfer_le n (h, z.1, z.2)
      have hk := E.k_pos
      have h4 : 0 ≤ E.k * c.transfer n (h, z.1, z.2) := mul_nonneg hk.le h2
      have h5 : E.k * c.transfer n (h, z.1, z.2) ≤ E.k * E.C := mul_le_mul_of_nonneg_left h3 hk.le
      rw [abs_le] at h1 ⊢; constructor <;> linarith
    have hHm : Measurable fun z : Belief Θ × A => HV sol w π z :=
      (measurable_HV sol).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [← integral_sub (intble_of_bdd hOm _ hOb) (intble_of_bdd hHm _ fun z => abs_HV_le sol w π z)]
    exact abs_int_le _ hpt
lemma sv_eq (n : ℕ) (h : Hist Θ A Unit n) (hd : ¬ Deviated h) :
    senValueAt (pc sol hiid hBP hbar hclosed) (constPenal ρlow) n h =
      Vv sol (vs sol n h).1 (vs sol n h).2 := by
  have hδ := δ_mem E
  set M := (supNorm E.v + E.k * E.C) + (supNorm E.v + E.k * E.C + BV sol)
  have hlim : Tendsto (fun k => E.δ ^ k * M) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1 E.δ_lt_one
    simpa using this.mul_const M
  have : |senValueAt (pc sol hiid hBP hbar hclosed) (constPenal ρlow) n h -
      Vv sol (vs sol n h).1 (vs sol n h).2| ≤ 0 :=
    ge_of_tendsto' hlim fun k => sv_aux sol hiid hBP hbar hclosed k n h hd
  have := abs_nonpos_iff.1 this
  linarith
lemma senValue_pc :
    senValue (pc sol hiid hBP hbar hclosed) (constPenal ρlow) = sol.V sol.w0 := by
  set c := pc sol hiid hBP hbar hclosed
  set pen : PenalCode Θ A Unit := constPenal ρlow
  have hVm : Measurable fun h : Hist Θ A Unit 0 => Vv sol (vs sol 0 h).1 (vs sol 0 h).2 :=
    (measurable_Vv sol hclosed).comp (measurable_vs sol 0)
  rw [senValue_eq_integral]
  have e1 : ∫ h, senValueAt c pen 0 h ∂histLaw c pen 0 =
      ∫ h, Vv sol (vs sol 0 h).1 (vs sol 0 h).2 ∂histLaw c pen 0 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_histLaw_zero_eq c pen] with h hd
    exact sv_eq sol hiid hBP hbar hclosed 0 h hd
  have hVm' : Measurable fun r : Rec Θ A Unit =>
      Vv sol (vs sol 0 (fun _ : Finset.Iic 0 => r)).1 (vs sol 0 (fun _ : Finset.Iic 0 => r)).2 :=
    hVm.comp (measurable_pi_lambda _ fun _ => measurable_id)
  rw [e1, histLaw_zero, integral_map (by fun_prop) hVm.aestronglyMeasurable, initLaw,
    integral_map (by fun_prop) hVm'.aestronglyMeasurable]
  rw [int_sv E μ₀ (fun p => Vv sol (vs sol 0 (fun _ : Finset.Iic 0 =>
    ((μ₀, defaultAction A, defaultAction A, p.1, p.2) : Rec Θ A Unit))).1
    (vs sol 0 (fun _ : Finset.Iic 0 =>
    ((μ₀, defaultAction A, defaultAction A, p.1, p.2) : Rec Θ A Unit))).2)]
  have hFm : Measurable (Fs sol sol.w0) := (measurable_Fs sol).comp (measurable_const.prodMk measurable_id)
  have e2 : ∫ ω : unitInterval, Vv sol (vs sol 0 (fun _ : Finset.Iic 0 =>
      ((μ₀, defaultAction A, defaultAction A, (), ω) : Rec Θ A Unit))).1
      (vs sol 0 (fun _ : Finset.Iic 0 =>
      ((μ₀, defaultAction A, defaultAction A, (), ω) : Rec Θ A Unit))).2 =
      ∫ ω : unitInterval, Vv sol sol.w0 (Fs sol sol.w0 ω) := rfl
  have hVw : Measurable fun π : Cpl Θ => Vv sol sol.w0 π :=
    (measurable_Vv sol hclosed).comp (measurable_const.prodMk measurable_id)
  rw [e2, ← integral_map (f := fun π => Vv sol sol.w0 π) hFm.aemeasurable hVw.aestronglyMeasurable,
    map_Fs]
  exact claimB sol hclosed sol.w0_mem
end Contract
end EX2
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace PayPersuade
namespace PPA
namespace EX2
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
section Contract
variable [Nonempty Θ] {E : Env Θ A Unit} {μ₀ : Belief Θ} {Sx : Set (ProbabilityMeasure (Belief Θ))}
  {ρbar ρlow : ProbabilityMeasure (Belief Θ)} (sol : FESol E Sx ρbar ρlow)
  (hiid : E.IsIID μ₀) (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
  (hbar : IsBoundedPosetWith Sx ρbar) (hclosed : WeakStarClosed Sx)
def goodSet (sol : FESol E Sx ρbar ρlow) : Set (ℝ × Cpl Θ) :=
  {x | MartCpl Sx ρbar x.2 ∧ St sol x {z | ¬ ((1 - E.δ) * E.staticValue z.1 +
    E.δ * E.noTransferValue (ρlow : Measure (Belief Θ)) ≤ HR sol x.1 x.2 z)} = 0}
include hclosed in
lemma measurableSet_goodSet : MeasurableSet (goodSet sol) := by
  set uL := E.noTransferValue (ρlow : Measure (Belief Θ))
  have hT : MeasurableSet {p : (ℝ × Cpl Θ) × (Belief Θ × A) |
      HR sol p.1.1 p.1.2 p.2 < (1 - E.δ) * E.staticValue p.2.1 + E.δ * uL} := by
    refine measurableSet_lt ((measurable_HR sol).comp (show Measurable
      (fun p : (ℝ × Cpl Θ) × (Belief Θ × A) => (p.1.1, (p.1.2, p.2))) by fun_prop)) ?_
    exact (measurable_const.mul ((measurable_staticValue E).comp (by fun_prop))).add
      measurable_const
  have hm := Kernel.measurable_kernel_prodMk_left (κ := St sol) hT
  have e : goodSet sol = (Prod.snd ⁻¹' {π : Cpl Θ | MartCpl Sx ρbar π}) ∩
      (fun x => St sol x (Prod.mk x ⁻¹' {p : (ℝ × Cpl Θ) × (Belief Θ × A) |
        HR sol p.1.1 p.1.2 p.2 < (1 - E.δ) * E.staticValue p.2.1 + E.δ * uL})) ⁻¹' {0} := by
    ext x
    simp only [goodSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, not_le]
    rfl
  rw [e]
  exact (measurable_snd (measurableSet_martCpl Sx ρbar hclosed)).inter
    (hm (measurableSet_singleton 0))
include hclosed in
lemma ae_goodSet {w : ℝ} (hw : w ∈ Icc (wlo E) (whi E ρbar)) :
    ∀ᵐ π ∂Ppi sol w, (w, π) ∈ goodSet sol := by
  filter_upwards [claimC sol hclosed hw] with π hπ
  refine ⟨hπ.1, ?_⟩
  rw [← ae_iff]
  exact hπ.2
include hclosed in
lemma wE_le_int_Rv (x : ℝ × (Cpl Θ × Belief Θ × A)) :
    wE sol x ≤ ∫ ω, Rv sol (nx sol x ω).1 (nx sol x ω).2 := by
  rw [int_nx sol x (F := fun p => Rv sol p.1 p.2) (measurable_Rv sol hclosed) _
    fun p => abs_Rv_le sol p.1 p.2, wE]
  refine integral_mono (intble_of_bdd ((measurable_wval E ρbar).comp (by fun_prop)) _
    fun xy => abs_wval_le E ρbar _) ?_ fun xy => claimA sol hclosed (wval_mem E ρbar xy.2)
  exact intble_of_bdd (meas_kint (Ppi sol) (f := fun y π' => Rv sol y π')
      (measurable_Rv sol hclosed) |>.comp ((measurable_wval E ρbar).comp measurable_snd)) _
    fun xy => abs_int_le _ fun π' => abs_Rv_le sol _ π'
include hiid hBP hbar hclosed
lemma HR_le_obeyValue (n : ℕ) (h : Hist Θ A Unit n) (hd : ¬ Deviated h) (z : Belief Θ × A) :
    HR sol (vs sol n h).1 (vs sol n h).2 z ≤
      obeyValue (pc sol hiid hBP hbar hclosed) (constPenal ρlow) n h z.1 z.2 := by
  set c := pc sol hiid hBP hbar hclosed
  set pen : PenalCode Θ A Unit := constPenal ρlow
  set x : ℝ × (Cpl Θ × Belief Θ × A) := ((vs sol n h).1, ((vs sol n h).2, z.1, z.2))
  have hδ := δ_mem E
  have hU : Measurable fun ω : unitInterval =>
      recValueAt c pen RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, (), ω)) :=
    (measurable_recValueAt c pen RStrategy.obey (n + 1)).comp
      ((measurable_append n).comp (measurable_const.prodMk (by fun_prop)))
  have hR : Measurable fun ω : unitInterval => Rv sol (nx sol x ω).1 (nx sol x ω).2 :=
    (measurable_Rv sol hclosed).comp ((measurable_nx sol).comp
      (measurable_const.prodMk measurable_id))
  have hstep : ∀ ω : unitInterval, Rv sol (nx sol x ω).1 (nx sol x ω).2 ≤
      recValueAt c pen RStrategy.obey (n + 1) (h.append (z.1, z.2, z.2, (), ω)) := by
    intro ω
    have := rv_le sol hiid hBP hbar hclosed (n + 1) (h.append (z.1, z.2, z.2, (), ω))
      (not_dev_append hd z.1 z.2 ((), ω))
    rwa [show vs sol (n + 1) (h.append (z.1, z.2, z.2, (), ω)) = nx sol x ω from by
      rw [vs_append]; rfl] at this
  have hmono := integral_mono (μ := (volume : Measure unitInterval))
    (intble_of_bdd hR _ fun ω => abs_Rv_le sol _ _)
    (intble_of_bdd hU _ fun ω => abs_recValueAt_le c pen _ _ _) hstep
  have hA := wE_le_int_Rv sol hclosed x
  unfold obeyValue
  rw [int_sv E z.1 (fun y => recValueAt c pen RStrategy.obey (n + 1)
    (h.append (z.1, z.2, z.2, y.1, y.2))), pc_transfer]
  unfold HR
  have : E.δ * wE sol x ≤ E.δ * ∫ ω, recValueAt c pen RStrategy.obey (n + 1)
      (h.append (z.1, z.2, z.2, (), ω)) :=
    mul_le_mul_of_nonneg_left (hA.trans hmono) hδ.1
  linarith
lemma ae_vs_good (n : ℕ) :
    ∀ᵐ h ∂histLaw (pc sol hiid hBP hbar hclosed) (constPenal ρlow) n, vs sol n h ∈ goodSet sol := by
  set c := pc sol hiid hBP hbar hclosed
  set pen : PenalCode Θ A Unit := constPenal ρlow
  have hGm := measurableSet_goodSet sol hclosed
  cases n with
  | zero =>
    rw [histLaw_zero, initLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    refine (ae_map_iff (by fun_prop) ((measurable_vs sol 0) hGm)).2 ?_
    rw [signalKernel_unit, Measure.dirac_prod]
    refine (ae_map_iff (by fun_prop) (((measurable_vs sol 0).comp (by fun_prop)) hGm)).2 ?_
    have hFm : Measurable (Fs sol sol.w0) :=
      (measurable_Fs sol).comp (measurable_const.prodMk measurable_id)
    have h1 : ∀ᵐ π ∂(volume : Measure unitInterval).map (Fs sol sol.w0), (sol.w0, π) ∈ goodSet sol := by
      rw [map_Fs]; exact ae_goodSet sol hclosed sol.w0_mem
    exact ae_of_ae_map hFm.aemeasurable h1
  | succ n =>
    rw [histLaw_succ]
    have hS : MeasurableSet {h' : Hist Θ A Unit (n + 1) | vs sol (n + 1) h' ∈ goodSet sol} :=
      (measurable_vs sol (n + 1)) hGm
    refine (ae_map_iff (measurable_append n).aemeasurable hS).2 ?_
    refine Measure.ae_compProd_of_ae_ae ((measurable_append n) hS) ?_
    filter_upwards [ae_notDeviated_histLaw c pen n] with h hd
    rw [stepKernel_obey c pen n h hd]
    set S : Set (Rec Θ A Unit) := {r | vs sol (n + 1) (h.append r) ∈ goodSet sol}
    have hSm : MeasurableSet S :=
      ((measurable_vs sol (n + 1)).comp ((measurable_append n).comp
        (measurable_const.prodMk measurable_id))) hGm
    rw [ae_iff]
    refine le_antisymm ((Measure.bind_apply_le _ hSm.compl).trans ?_) bot_le
    refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero ?_) |>.trans le_rfl
    refine Eventually.of_forall fun z => ?_
    have hg : Measurable fun y : Unit × unitInterval => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A Unit) := by
      fun_prop
    simp only [Pi.zero_apply]
    rw [Measure.map_apply hg hSm.compl, signalKernel_unit, Measure.dirac_prod,
      Measure.map_apply (by fun_prop) (hg hSm.compl)]
    have hnx := ae_nx sol ((vs sol n h).1, ((vs sol n h).2, z.1, z.2)) hGm
      (fun w hw => ae_goodSet sol hclosed hw)
    rw [ae_iff] at hnx
    refine le_antisymm (le_trans (measure_mono ?_) hnx.le) bot_le
    intro ω hω
    simp only [mem_preimage, mem_compl_iff, S, mem_setOf_eq] at hω
    rw [vs_append] at hω
    exact hω
lemma intIC_pc : IntIC (pc sol hiid hBP hbar hclosed) (constPenal ρlow)
    (fun _ _ => E.noTransferValue (ρlow : Measure (Belief Θ))) := by
  intro n
  filter_upwards [ae_vs_good sol hiid hBP hbar hclosed n,
    ae_notDeviated_histLaw (pc sol hiid hBP hbar hclosed) (constPenal ρlow) n] with h hG hd
  rw [pc_stage, cl_of_mart Sx ρbar hG.1]
  have hz : ∀ᵐ z ∂St sol ((vs sol n h).1, (vs sol n h).2), (1 - E.δ) * E.staticValue z.1 +
      E.δ * E.noTransferValue (ρlow : Measure (Belief Θ)) ≤ HR sol (vs sol n h).1 (vs sol n h).2 z := by
    rw [ae_iff]; exact hG.2
  filter_upwards [hz] with z hz
  intro b hb
  have hδ := δ_mem E
  have h1 : devVal E (fun _ _ => E.noTransferValue (ρlow : Measure (Belief Θ))) n h z.1 z.2 b =
      (1 - E.δ) * E.expU z.1 b + E.δ * E.noTransferValue (ρlow : Measure (Belief Θ)) := by
    unfold devVal
    rw [integral_const]
    simp
  rw [h1]
  have h2 := expU_le_staticValue E z.1 b
  have h3 := HR_le_obeyValue sol hiid hBP hbar hclosed n h hd z
  have h4 : (1 - E.δ) * E.expU z.1 b ≤ (1 - E.δ) * E.staticValue z.1 :=
    mul_le_mul_of_nonneg_left h2 (by linarith [hδ.2])
  linarith
lemma obedient_pc : Obedient (pc sol hiid hBP hbar hclosed) (constPenal ρlow) :=
  obedient_of_intIC _ _ _ (fun _ => measurable_const)
    ⟨|E.noTransferValue (ρlow : Measure (Belief Θ))|, fun _ _ => le_rfl⟩
    (penalBound_const E μ₀ hiid ρlow) (intIC_pc sol hiid hBP hbar hclosed)
lemma experiment_pc (n : ℕ) (h : Hist Θ A Unit n) :
    (pc sol hiid hBP hbar hclosed).experiment n h =
      ((cl Sx ρbar (vs sol n h).2 : Cpl Θ) : Measure (Belief Θ × Belief Θ)).map Prod.fst := by
  rw [Contract.experiment, pc_stage, St_fst]
end Contract
end EX2
theorem policy_contract {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
    (hclosed : WeakStarClosed Sx)
    (ρbar : ProbabilityMeasure (Belief Θ)) (hbar : IsBoundedPosetWith Sx ρbar)
    (ρlow : ProbabilityMeasure (Belief Θ)) (hlow : IsLeastInformative E Sx ρlow)
    (sol : FESol E Sx ρbar ρlow) :
    ∃ (c : Contract E μ₀) (π : ∀ n, Hist Θ A Unit n → Cpl Θ),
      UsesOnly Sx c ∧ Obedient c (constPenal ρlow) ∧
      senValue c (constPenal ρlow) = sol.V sol.w0 ∧ (∀ n, Measurable (π n)) ∧
      ∀ n h, CouplingOf (c.experiment n h) ρbar (π n h) := by
  haveI : Nonempty Θ := nonempty_of_isProbabilityMeasure (μ₀ : Measure Θ)
  refine ⟨EX2.pc sol hiid hBP hbar hclosed, fun n h => EX2.cl Sx ρbar (EX2.vs sol n h).2,
    fun n h => ?_, EX2.obedient_pc sol hiid hBP hbar hclosed,
    EX2.senValue_pc sol hiid hBP hbar hclosed,
    fun n => (EX2.measurable_cl Sx ρbar hclosed).comp (EX2.measurable_vs sol n).snd,
    fun n h => ?_⟩
  · have h1 := EX2.couplingOf_of_mart Sx ρbar (EX2.martCpl_cl Sx ρbar hbar (EX2.vs sol n h).2)
    exact ⟨_, h1.1, by rw [EX2.experiment_pc]; rfl⟩
  · have h1 := EX2.couplingOf_of_mart Sx ρbar (EX2.martCpl_cl Sx ρbar hbar (EX2.vs sol n h).2)
    rw [EX2.experiment_pc]
    exact h1.2
end PPA
end PayPersuade
end
section
end


