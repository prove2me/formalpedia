-- Prove2me | solution 1 for SelDisclosure.claim_20
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:03.008508+00:00
-- url     : https://prove2.me/submissions/bfb6a297-a41f-4e83-80f5-896b2bd5b6d3

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_87.hex_98.Def_SelDisclosure_HasCredibleInclusiveAnnouncement
open MeasureTheory ProbabilityTheory Filter Topology

open SelDisclosure

noncomputable section

universe u
open scoped ENNReal

private def g : ℝ → ℝ := (Set.Icc 0 1).indicator (fun x : ℝ => 2 - 2*x)

private theorem gi : Integrable g :=
  (show Continuous (fun x : ℝ => 2 - 2*x) by fun_prop).integrableOn_Icc.integrable_indicator
    measurableSet_Icc

private theorem gt : ∫ x, g x = 1 := by
  unfold g
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      (by exact (show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  norm_num [intervalIntegral.integral_const, integral_id]

private theorem gd : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter g n) (Set.Iic x) x := by
  suffices h : ∀ n, ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ Set.EqOn (leftDerivIter g n) f (Set.Ioc 0 1) by
    intro n x hx
    obtain ⟨f,hf,he⟩ := h n
    apply ((hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      _ (he hx)).differentiableWithinAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    exact he ⟨hy, le_trans hy' hx.2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun x => 2 - 2*x, by fun_prop, ?_⟩
    intro x hx
    simp [leftDerivIter, g, Set.indicator_of_mem (Set.Ioc_subset_Icc_self hx)]
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨deriv f, (contDiff_succ_iff_deriv.mp (hf.of_le (show ⊤ + 1 ≤ _ from le_top))).2.2, ?_⟩
    intro x hx
    rw [leftDerivIter]
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Iic x)
    apply (hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq _ (he hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    exact he ⟨hy, le_trans hy' hx.2⟩

private abbrev X := ULift.{u} (Fin 2)
private abbrev T := ℝ × Fin 2
private abbrev M := X.{u} → ℝ

private def model : Game 2 X.{u} where
  θ := fun j => j.val
  θ_mono := by intro i j h; exact Nat.cast_le.mpr h
  prior := fun j => j.val
  prior_nonneg := by intro j; positivity
  prior_sum := by simp [Fin.sum_univ_two]
  f := fun j d => if d = ULift.up j then 1 else 0
  f_nonneg := by intro j d; split <;> simp
  f_sum := by intro j; simp
  g := fun _ => g
  g_nonneg := by
    intro j x
    unfold g
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; linarith [hx.2]
    · simp [hx]
  g_support := fun _ _ hx => Set.indicator_of_notMem hx _
  g_integrable := fun _ => gi
  g_total := fun _ => gt

private theorem mainData : MainTextData model.{u} := by
  refine ⟨g, fun _ => rfl, ?_, by simp [g], gd⟩
  exact (show Continuous (fun x : ℝ => 2 - 2*x) by fun_prop).continuousOn.congr
    (fun _ hx => Set.indicator_of_mem hx _)

private def belief (m : M.{u}) (j : Fin 2) : ℝ :=
  if 0 < m ⟨1⟩ then j.val else 1 - j.val

private theorem bm (j : Fin 2) : Measurable (fun m : M.{u} => belief m j) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _))
    measurable_const measurable_const

private def showAll := dataset model.{u}
private theorem dm : Measurable showAll.{u} := by
  apply measurable_pi_lambda
  intro d
  exact measurable_fst.mul ((measurable_of_finite (fun j => model.f j d)).comp measurable_snd)
private def truth : Kernel T M.{u} := Kernel.deterministic _ dm

private theorem valid (t : T) (h : 0 ≤ t.1) : CanSend (dataset model.{u} t) (showAll t) := by
  exact ⟨fun d => mul_nonneg h (model.f_nonneg _ d), le_rfl⟩

private theorem best (t : T) (m : M.{u}) (hm : CanSend (dataset model t) m) :
    postMean model.{u} belief m ≤ postMean model.{u} belief (showAll.{u} t) := by
  have h : m ⟨1⟩ ≤ showAll t ⟨1⟩ := hm.2 _
  simp [postMean, model, belief, Fin.sum_univ_two]
  split_ifs <;> linarith

private theorem pay (t : T) (ht : 0 ≤ t.1) :
    outcomeAt model.{u} belief (dataset model t) = if 0 < showAll.{u} t ⟨1⟩ then 1 else 0 := by
  have h : outcomeAt model.{u} belief (dataset model t) = postMean model.{u} belief (showAll.{u} t) := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨_, valid _ ht, rfl⟩, ?_⟩
    rintro _ ⟨m,hm,rfl⟩
    exact best _ _ hm
  rw [h]; simp [postMean, belief, model, showAll, dataset, Fin.sum_univ_two]

private def ν : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (g x))
private theorem law : typeLaw model.{u} = ν.map (fun x => (x, (1 : Fin 2))) := by
  simp [typeLaw, model, Fin.sum_univ_two, ν]
private theorem total : typeLaw model.{u} Set.univ = 1 := by
  rw [law, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, ν,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal gi (Eventually.of_forall (model.{u}.g_nonneg 1)), gt]
  simp
private instance : IsFiniteMeasure (typeLaw model.{u}) := ⟨by rw [total]; simp⟩

private theorem support : ∀ᵐ t ∂typeLaw model.{u}, t.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ t.2 = 1 := by
  have hm : MeasurableSet {t : T | t.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ t.2 = 1} :=
    (measurable_fst measurableSet_Ioc).inter (measurable_snd (measurableSet_singleton _))
  rw [law, ae_map_iff (by fun_prop) hm, ν, ae_withDensity_iff' gi.aemeasurable.ennreal_ofReal]
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  intro hd
  have h : x ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hn
    exact hd (by simp [g, hn])
  exact ⟨⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩, rfl⟩

private theorem bayes : BayesConsistent model.{u} truth belief := by
  refine ⟨bm, ?_⟩
  intro j A hA
  have hE : MeasurableSet {t : T | t.2 = j} := measurable_snd (measurableSet_singleton j)
  have hid : (fun t => ENNReal.ofReal (belief (showAll.{u} t) j))
      =ᵐ[typeLaw model.{u}] {t : T | t.2 = j}.indicator (1 : T → ℝ≥0∞) := by
    filter_upwards [support.{u}] with t ht
    fin_cases j <;> simp [Set.indicator, belief, showAll, dataset, model, ht.1.1, ht.2]
  unfold msgLaw jointLaw truth
  have hg : Measurable (fun a => (a, showAll.{u} a)) := measurable_id.prodMk dm
  have hB : MeasurableSet {p : T × M.{u} | p.1.2 = j ∧ p.2 ∈ A} :=
    (measurable_fst hE).inter (measurable_snd hA)
  rw [Measure.compProd_deterministic, Measure.map_map measurable_snd hg]
  simp only [Function.comp_def]
  rw [setLIntegral_map hA (bm j).ennreal_ofReal dm, Measure.map_apply hg hB,
    lintegral_congr_ae (ae_restrict_of_ae hid), lintegral_indicator_one hE,
    Measure.restrict_apply hE]
  rfl

private theorem eqm : IsImitationEq model.{u} truth belief := by
  refine ⟨⟨by unfold truth; infer_instance, ?_, bayes, ?_⟩, ?_⟩
  · intro m
    constructor
    · intro j; fin_cases j <;> unfold belief <;> split <;> norm_num
    · rw [Fin.sum_univ_two]; unfold belief; split <;> norm_num
  · intro t ht
    rw [truth, Kernel.deterministic_apply, Measure.dirac_apply]
    apply Set.indicator_of_notMem
    exact not_not.mpr ⟨valid _ ht.1, best _⟩
  · intro t ht
    rw [truth, Kernel.deterministic_apply]
    refine ⟨?_, ?_, fun _ => rfl⟩
    · rw [Measure.dirac_apply]
      exact Set.indicator_of_notMem (not_not.mpr ⟨_, ht, t.2, rfl⟩) _
    · rw [pay _ ht.1]
      rcases t with ⟨x,i⟩
      fin_cases i <;> simp [showAll, dataset, model]
      split <;> norm_num

private theorem uniformCounterexample : ¬ (∀ {J : ℕ} {D : Type u} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β),
    ¬ HasCredibleInclusiveAnnouncement G β ∧
    ∀ (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ), IsPBE G σ' β' →
      0 < typeLaw G {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        outcomeAt G β' (dataset G t) ≠ outcomeAt G β (dataset G t)} →
      HasCredibleInclusiveAnnouncement G β') := by
  intro h
  apply (h model.{u} mainData _ _ eqm).1
  let A := announcers model.{u} belief Set.univ 1
  have mem (t : T) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) : t ∈ A := by
    refine ⟨⟨ht, _, Set.mem_univ _, valid _ ht.1⟩, ?_⟩
    rw [pay _ ht.1]; split <;> norm_num
  have hall : ∀ᵐ t ∂typeLaw model.{u}, t ∈ A := support.mono (fun t ht =>
    mem t (Set.Ioc_subset_Icc_self ht.1))
  refine ⟨Set.univ, 1, truth, ?_, ?_, eqm.1.1, ?_, ?_⟩
  · change 0 < typeLaw model.{u} A
    rw [measure_congr (show A =ᵐ[typeLaw model.{u}] Set.univ from
      hall.mono (fun _ ht => propext (iff_true_intro ht))), total]
    norm_num
  · refine ⟨(0,0), mem _ (by simp), ?_⟩
    rw [pay _ (by norm_num)]
    simp [showAll, dataset]
  · intro t ht
    rw [truth, Kernel.deterministic_apply, Measure.dirac_apply]
    exact Set.indicator_of_notMem (not_not.mpr ⟨Set.mem_univ _, valid _ ht.1.1.1⟩) _
  · intro B hB
    have hr : (typeLaw model.{u}).restrict A = typeLaw model.{u} :=
      Measure.restrict_eq_self_of_ae_mem hall
    change (∑ j, model.{u}.θ j * (((typeLaw model.{u}).restrict A ⊗ₘ truth.{u})
      {p | p.1.2 = j ∧ p.2 ∈ B}).toReal) = 1 * (((typeLaw model.{u}).restrict A ⊗ₘ truth.{u})
      {p | p.2 ∈ B}).toReal
    rw [hr, Fin.sum_univ_two, truth, Measure.compProd_deterministic]
    have hg : Measurable (fun a => (a, showAll.{u} a)) := measurable_id.prodMk dm
    have h1 : MeasurableSet {p : T × M.{u} | p.1.2 = 1 ∧ p.2 ∈ B} :=
      (measurable_fst (measurable_snd (measurableSet_singleton _))).inter (measurable_snd hB)
    have h2 : MeasurableSet {p : T × M.{u} | p.2 ∈ B} := measurable_snd hB
    rw [Measure.map_apply hg h1, Measure.map_apply hg h2,
      show model.{u}.θ 0 = 0 by simp [model], show model.{u}.θ 1 = 1 by simp [model],
      zero_mul, zero_add, one_mul, one_mul]
    congr 1
    apply measure_congr
    filter_upwards [support.{u}] with t ht
    apply propext
    change (t.2 = 1 ∧ showAll t ∈ B) ↔ showAll t ∈ B
    exact and_iff_right ht.2

-- Fix the universe for the platform’s closed contradiction check.
theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β),
    ¬ HasCredibleInclusiveAnnouncement G β ∧
    ∀ (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ), IsPBE G σ' β' →
      0 < typeLaw G {t : ℝ × Fin J | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        outcomeAt G β' (dataset G t) ≠ outcomeAt G β (dataset G t)} →
      HasCredibleInclusiveAnnouncement G β') :=
  uniformCounterexample.{0}
