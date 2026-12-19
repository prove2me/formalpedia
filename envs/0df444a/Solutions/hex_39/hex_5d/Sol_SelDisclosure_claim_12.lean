-- Prove2me | solution 1 for SelDisclosure.claim_12
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:50:09.437486+00:00
-- url     : https://prove2.me/submissions/c92e4e77-4022-4584-94b6-165f6bb84bd6

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters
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

private abbrev T := ℝ × Fin 3
private def left (j : Fin 3) : ℝ := if j = 0 then 1 else if j = 1 then 0 else 1/2
private theorem leftBounds (j : Fin 3) : 0 ≤ left j ∧ left j ≤ 1 := by
  unfold left; split_ifs <;> norm_num

private def util (a t : ℝ) := -(a - t)^2

variable {D : Type*} [Fintype D] [DecidableEq D]

private def model (a b : D) (p : Fin 3 → ℝ) (hp : IsBeliefVec p) : Game 3 D where
  θ := fun j => j.val
  θ_mono := by intro i j h; exact Nat.cast_le.mpr h
  prior := p
  prior_nonneg := hp.1
  prior_sum := hp.2
  f := fun j d => (if d = a then left j else 0) + (if d = b then 1 - left j else 0)
  f_nonneg := by
    intro j d
    obtain ⟨h1,h2⟩ := leftBounds j
    split_ifs <;> linarith
  f_sum := by intro j; simp [Finset.sum_add_distrib]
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

private theorem mainData (a b : D) (p : Fin 3 → ℝ) (hp : IsBeliefVec p) :
    MainTextData (model a b p hp) := by
  refine ⟨g, fun _ => rfl, ?_, by simp [g], gd⟩
  exact (show Continuous (fun x : ℝ => 2 - 2*x) by fun_prop).continuousOn.congr
    (fun _ hx => Set.indicator_of_mem hx _)

omit [DecidableEq D] in
private theorem proper (G : Game 3 D) : IsReceiverUtility G util := by
  intro p hp
  let t := ∑ j, p j * G.θ j
  let U := fun a => ∑ j, p j * util a (G.θ j)
  have diff (x y : ℝ) : U y - U x = (y-x)*(2*t-x-y) := by
    unfold U t
    calc
      _ = ∑ j, (p j * (-y^2 + x^2) + (2*(y-x))*(p j * G.θ j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold util; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.2]; ring
  refine ⟨by unfold util; fun_prop, ?_, ?_⟩
  · intro x hx y hy hxy
    apply sub_pos.mp
    rw [diff]
    exact mul_pos (sub_pos.mpr hxy) (by change y ≤ t at hy; linarith)
  · intro x hx y hy hxy
    apply sub_neg.mp
    rw [diff]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (by change t ≤ x at hx; linarith)

private def state (a b : D) (m : D → ℝ) : Fin 3 :=
  if 0 < m b then (if 0 < m a then 2 else 1) else 0

private def belief (a b : D) (m : D → ℝ) (j : Fin 3) : ℝ := if state a b m = j then 1 else 0

omit [Fintype D] [DecidableEq D] in
private theorem sm (a b : D) : Measurable (state a b) := by
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply b))
  · exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply a))
      measurable_const measurable_const
  · exact measurable_const

omit [Fintype D] [DecidableEq D] in
private theorem bm (a b : D) (j : Fin 3) : Measurable (fun m => belief a b m j) :=
  Measurable.ite (sm a b (measurableSet_singleton j)) measurable_const measurable_const

omit [DecidableEq D] in
private theorem val (G : Game 3 D) (a b : D) (m : D → ℝ) :
    postMean G (belief a b) m = G.θ (state a b m) := by
  unfold postMean belief
  rw [Finset.sum_eq_single (state a b m)]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

private theorem classify {a b : D} (hn : a ≠ b) (p : Fin 3 → ℝ) (hp : IsBeliefVec p)
    (t : T) (ht : 0 < t.1) : state a b (dataset (model a b p hp) t) = t.2 := by
  rcases t with ⟨x,i⟩
  change 0 < x at ht
  fin_cases i <;> simp +decide [state, dataset, model, hn, hn.symm, left, ht]
  norm_num

omit [Fintype D] [DecidableEq D] in
private theorem mono (a b : D) {m m' : D → ℝ} (hm : m ≤ m') : state a b m ≤ state a b m' := by
  unfold state
  split_ifs <;> first | decide | linarith [hm a, hm b]

omit [DecidableEq D] in
private theorem dataMeas (G : Game 3 D) : Measurable (dataset G) := by
  apply measurable_pi_lambda
  intro d
  exact measurable_fst.mul ((measurable_of_finite (fun j => G.f j d)).comp measurable_snd)

private def truth (G : Game 3 D) := Kernel.deterministic _ (dataMeas G)

private instance finiteTypes (G : Game 3 D) : IsFiniteMeasure (typeLaw G) := by
  constructor
  rw [typeLaw, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  have := isFiniteMeasure_withDensity_ofReal (G.g_integrable j).hasFiniteIntegral
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private instance finiteJoint (G : Game 3 D) (σ : Kernel (ℝ × Fin 3) (D → ℝ))
    [IsMarkovKernel σ] : IsFiniteMeasure (jointLaw G σ) := by
  unfold jointLaw
  infer_instance

omit [DecidableEq D] in
private theorem support (G : Game 3 D) : ∀ᵐ t ∂typeLaw G, t.1 ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [typeLaw, ae_finsetSum_measure_iff]
  intro j _
  apply Measure.ae_smul_measure
  rw [ae_map_iff (by fun_prop) (show MeasurableSet {t : ℝ × Fin 3 | t.1 ∈ Set.Ioc (0 : ℝ) 1}
    from measurable_fst measurableSet_Ioc)]
  rw [ae_withDensity_iff' (G.g_integrable j).aemeasurable.ennreal_ofReal]
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  intro hd
  have h : x ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hn
    exact hd (by rw [G.g_support j x hn]; simp)
  exact ⟨lt_of_le_of_ne h.1 hx.symm, h.2⟩

private theorem reveal {a b : D} (hn : a ≠ b) (p : Fin 3 → ℝ) (hp : IsBeliefVec p) :
    let G := model a b p hp
    IsImitationEq G (truth G) (belief a b) ∧ eqReceiverPayoff G util (truth G) (belief a b) = 0 := by
  intro G
  have actual : ∀ᵐ t ∂typeLaw G, state a b (dataset G t) = t.2 :=
    (support G).mono fun t ht => classify hn p hp t ht.1
  have hg : Measurable (fun t => (t, dataset G t)) := measurable_id.prodMk (dataMeas G)
  have best (t : T) (m) (hm : CanSend (dataset G t) m) :
      postMean G (belief a b) m ≤ postMean G (belief a b) (dataset G t) := by
    rw [val, val]; exact G.θ_mono (mono a b hm.2)
  have valid (t : T) (ht : 0 ≤ t.1) : CanSend (dataset G t) (dataset G t) :=
    ⟨fun d => mul_nonneg ht (G.f_nonneg _ d), le_rfl⟩
  refine ⟨⟨⟨by unfold truth; infer_instance, ?_, ⟨bm _ _, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro m
    refine ⟨fun j => by unfold belief; split <;> simp, ?_⟩
    simp [belief]
  · intro j A hA
    have hE : MeasurableSet {t : T | t.2 = j} := measurable_snd (measurableSet_singleton j)
    have hid : (fun t => ENNReal.ofReal (belief a b (dataset G t) j))
        =ᵐ[typeLaw G] {t : T | t.2 = j}.indicator (1 : T → ℝ≥0∞) := by
      filter_upwards [actual] with t ht
      by_cases he : t.2 = j <;> simp [Set.indicator, belief, ht, he]
    unfold msgLaw jointLaw truth
    have hB : MeasurableSet {q : T × (D → ℝ) | q.1.2 = j ∧ q.2 ∈ A} :=
      (measurable_fst hE).inter (measurable_snd hA)
    rw [Measure.compProd_deterministic, Measure.map_map measurable_snd hg]
    simp only [Function.comp_def]
    rw [setLIntegral_map hA (bm a b j).ennreal_ofReal (dataMeas G), Measure.map_apply hg hB,
      lintegral_congr_ae (ae_restrict_of_ae hid), lintegral_indicator_one hE,
      Measure.restrict_apply hE]
    rfl
  · intro t ht
    rw [truth, Kernel.deterministic_apply, Measure.dirac_apply]
    apply Set.indicator_of_notMem
    exact not_not.mpr ⟨valid _ ht.1, best _⟩
  · intro t ht
    rw [truth, Kernel.deterministic_apply]
    refine ⟨?_, ?_, fun _ => rfl⟩
    · rw [Measure.dirac_apply]
      exact Set.indicator_of_notMem (not_not.mpr ⟨_, ht, t.2, rfl⟩) _
    · have he : outcomeAt G (belief a b) (dataset G t) = postMean G (belief a b) (dataset G t) := by
        apply IsGreatest.csSup_eq
        refine ⟨⟨_, valid _ ht.1, rfl⟩, ?_⟩
        rintro _ ⟨m,hm,rfl⟩; exact best _ _ hm
      rw [he, val]
      intro h
      apply False.elim (not_le_of_gt h (G.θ_mono _))
      rcases ht.1.eq_or_lt with hz|hz
      · simp [state, dataset, ← hz]
      · exact (classify hn p hp t hz).le
  · unfold eqReceiverPayoff jointLaw truth
    rw [Measure.compProd_deterministic]
    apply integral_eq_zero_of_ae
    refine (ae_map_iff hg.aemeasurable ?_).mpr ?_
    swap
    · filter_upwards [actual] with t ht
      simp [val, ht, util]
    · simp only [val, util]
      have ms := sm a b
      exact measurableSet_eq_fun ((((measurable_of_finite G.θ).comp (ms.comp measurable_snd)).sub
        ((measurable_of_finite G.θ).comp (measurable_snd.comp measurable_fst))).pow_const 2).neg
          measurable_const

private def prior : Fin 3 → ℝ := fun j => if j = 0 then 1 else 0
private theorem pr : IsBeliefVec prior := by
  exact ⟨fun j => by unfold prior; split <;> norm_num, by simp [prior]⟩

open Classical in
private theorem fails {D D'' : Type*} [Fintype D] [Fintype D''] [DecidableEq D] [DecidableEq D'']
    (a b : D) (c d : D'') (ab : a ≠ b) (cd : c ≠ d) (cover : ∀ x, x = a ∨ x = b) :
    ¬ (∀ (Gstar : Game 3 D) (hGstar : MainTextData Gstar) (hθ : StrictMono Gstar.θ)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility Gstar ur)
    (huniq : ∀ j k : Fin 3, j < k → ∀ d d' : D,
      (∀ d₀, ENNReal.ofReal (Gstar.f k d₀) / ENNReal.ofReal (Gstar.f j d₀) ≤
        ENNReal.ofReal (Gstar.f k d) / ENNReal.ofReal (Gstar.f j d)) →
      (∀ d₀, ENNReal.ofReal (Gstar.f k d₀) / ENNReal.ofReal (Gstar.f j d₀) ≤
        ENNReal.ofReal (Gstar.f k d') / ENNReal.ofReal (Gstar.f j d')) → d = d')
    (π : Option (pairArgmaxSet Gstar.f) → D'') (hπ : ¬ Function.Injective π),
    ∃ p : Fin 3 → ℝ, IsBeliefVec p ∧
      ∀ (G1 : Game 3 (Option (pairArgmaxSet Gstar.f))) (G2 : Game 3 D''),
        G1.θ = Gstar.θ → G2.θ = Gstar.θ → G1.g = Gstar.g → G2.g = Gstar.g →
        G1.prior = p → G2.prior = p →
        (∀ j o, G1.f j o = mergeOutside Gstar.f (pairArgmaxSet Gstar.f) j o) →
        (∀ j d, G2.f j d = ∑ o ∈ Finset.univ.filter (fun o => π o = d), G1.f j o) →
        ∀ (σ1 : Kernel (ℝ × Fin 3) (Option (pairArgmaxSet Gstar.f) → ℝ))
          (β1 : (Option (pairArgmaxSet Gstar.f) → ℝ) → Fin 3 → ℝ)
          (σ2 : Kernel (ℝ × Fin 3) (D'' → ℝ)) (β2 : (D'' → ℝ) → Fin 3 → ℝ),
          IsImitationEq G1 σ1 β1 → IsImitationEq G2 σ2 β2 →
            eqReceiverPayoff G2 ur σ2 β2 < eqReceiverPayoff G1 ur σ1 β1) := by
  intro h
  let G := model a b prior pr
  let r := fun (j k : Fin 3) (x : D) => ENNReal.ofReal (G.f k x) / ENNReal.ofReal (G.f j x)
  have small (j k : Fin 3) (hjk : j < k) : (∀ x, x ≠ (if j = 0 then b else a) → r j k x <
      r j k (if j = 0 then b else a)) := by
    intro x hn
    rcases cover x with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
      simp +decide [r,G,model,left,ab,ab.symm] at hjk hn ⊢ <;>
      norm_num [ENNReal.div_zero, ENNReal.ofReal_ne_zero_iff]
  have maxAt (j k : Fin 3) (hjk : j < k) : ∀ x, r j k x ≤ r j k (if j = 0 then b else a) := by
    intro x
    by_cases he : x = (if j = 0 then b else a)
    · rw [he]
    · exact (small j k hjk x he).le
  have hu : ∀ j k : Fin 3, j < k → ∀ x y : D,
      (∀ z, r j k z ≤ r j k x) → (∀ z, r j k z ≤ r j k y) → x = y := by
    intro j k hjk x y hx hy
    have hx' := Classical.byContradiction (fun hne => (small j k hjk x hne).not_ge (hx _))
    have hy' := Classical.byContradiction (fun hne => (small j k hjk y hne).not_ge (hy _))
    exact hx'.trans hy'.symm
  let S := pairArgmaxSet G.f
  have ha : a ∈ S := ⟨1,2,by decide,maxAt 1 2 (by decide)⟩
  have hb : b ∈ S := ⟨0,1,by decide,maxAt 0 1 (by decide)⟩
  let l : Option S := some ⟨a,ha⟩
  let r' : Option S := some ⟨b,hb⟩
  have lr : l ≠ r' := by simp [l,r',ab]
  let π : Option S → D'' := fun o => if o = r' then d else c
  have hπ : ¬ Function.Injective π := by
    intro hi
    have : (none : Option S) = l := hi (by simp [π, lr, show none ≠ r' by simp [r']])
    simp [l] at this
  obtain ⟨p,hp,he⟩ := h G (mainData _ _ _ _) (fun i j hlt => Nat.cast_lt.mpr hlt)
    util (proper G) hu π hπ
  let G1 := model l r' p hp
  let G2 := model c d p hp
  have first : ∀ j o, G1.f j o = mergeOutside G.f S j o := by
    intro j o
    cases o with
    | none =>
      have hall : ∀ x : D, x ∈ S := by intro x; rcases cover x with rfl|rfl <;> assumption
      simp [G1,model,l,r',mergeOutside,hall]
    | some x => simp [G1,G,model,l,r',mergeOutside,Subtype.ext_iff]
  have second : ∀ j y, G2.f j y = ∑ o ∈ Finset.univ.filter (fun o => π o = y), G1.f j o := by
    intro j y
    simp [G1,G2,model,Finset.sum_add_distrib,π,lr,eq_comm (a := y)]
  have bad := he G1 G2 rfl rfl rfl rfl rfl rfl first second _ _ _ _
    (reveal lr p hp).1 (reveal cd p hp).1
  change eqReceiverPayoff (model c d p hp) util _ _ < eqReceiverPayoff (model l r' p hp) util _ _ at bad
  rw [(reveal lr p hp).2, (reveal cd p hp).2] at bad
  exact lt_irrefl _ bad

open Classical in
private theorem uniformCounterexample : ¬ (∀ {J : ℕ} {D D'' : Type*} [Fintype D] [Fintype D''] [DecidableEq D'']
    (Gstar : Game J D) (hGstar : MainTextData Gstar) (hθ : StrictMono Gstar.θ)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility Gstar ur)
    (huniq : ∀ j k : Fin J, j < k → ∀ d d' : D,
      (∀ d₀, ENNReal.ofReal (Gstar.f k d₀) / ENNReal.ofReal (Gstar.f j d₀) ≤
        ENNReal.ofReal (Gstar.f k d) / ENNReal.ofReal (Gstar.f j d)) →
      (∀ d₀, ENNReal.ofReal (Gstar.f k d₀) / ENNReal.ofReal (Gstar.f j d₀) ≤
        ENNReal.ofReal (Gstar.f k d') / ENNReal.ofReal (Gstar.f j d')) → d = d')
    (π : Option (pairArgmaxSet Gstar.f) → D'') (hπ : ¬ Function.Injective π),
    ∃ p : Fin J → ℝ, IsBeliefVec p ∧
      ∀ (G1 : Game J (Option (pairArgmaxSet Gstar.f))) (G2 : Game J D''),
        G1.θ = Gstar.θ → G2.θ = Gstar.θ → G1.g = Gstar.g → G2.g = Gstar.g →
        G1.prior = p → G2.prior = p →
        (∀ j o, G1.f j o = mergeOutside Gstar.f (pairArgmaxSet Gstar.f) j o) →
        (∀ j d, G2.f j d = ∑ o ∈ Finset.univ.filter (fun o => π o = d), G1.f j o) →
        ∀ (σ1 : Kernel (ℝ × Fin J) (Option (pairArgmaxSet Gstar.f) → ℝ))
          (β1 : (Option (pairArgmaxSet Gstar.f) → ℝ) → Fin J → ℝ)
          (σ2 : Kernel (ℝ × Fin J) (D'' → ℝ)) (β2 : (D'' → ℝ) → Fin J → ℝ),
          IsImitationEq G1 σ1 β1 → IsImitationEq G2 σ2 β2 →
            eqReceiverPayoff G2 ur σ2 β2 < eqReceiverPayoff G1 ur σ1 β1) := by
  intro h
  exact fails (ULift.up false) (ULift.up true) (ULift.up false) (ULift.up true)
    (by simp) (by simp) (by rintro ⟨_|_⟩ <;> simp) h

-- Fix the universe for the platform’s closed contradiction check.
open Classical in
theorem solution : ¬ (∀ {J : ℕ} {D D'' : Type} [Fintype D] [Fintype D''] [DecidableEq D'']
    (Gstar : Game J D) (hGstar : MainTextData Gstar) (hθ : StrictMono Gstar.θ)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility Gstar ur)
    (huniq : ∀ j k : Fin J, j < k → ∀ d d' : D,
      (∀ d₀, ENNReal.ofReal (Gstar.f k d₀) / ENNReal.ofReal (Gstar.f j d₀) ≤
        ENNReal.ofReal (Gstar.f k d) / ENNReal.ofReal (Gstar.f j d)) →
      (∀ d₀, ENNReal.ofReal (Gstar.f k d₀) / ENNReal.ofReal (Gstar.f j d₀) ≤
        ENNReal.ofReal (Gstar.f k d') / ENNReal.ofReal (Gstar.f j d')) → d = d')
    (π : Option (pairArgmaxSet Gstar.f) → D'') (hπ : ¬ Function.Injective π),
    ∃ p : Fin J → ℝ, IsBeliefVec p ∧
      ∀ (G1 : Game J (Option (pairArgmaxSet Gstar.f))) (G2 : Game J D''),
        G1.θ = Gstar.θ → G2.θ = Gstar.θ → G1.g = Gstar.g → G2.g = Gstar.g →
        G1.prior = p → G2.prior = p →
        (∀ j o, G1.f j o = mergeOutside Gstar.f (pairArgmaxSet Gstar.f) j o) →
        (∀ j d, G2.f j d = ∑ o ∈ Finset.univ.filter (fun o => π o = d), G1.f j o) →
        ∀ (σ1 : Kernel (ℝ × Fin J) (Option (pairArgmaxSet Gstar.f) → ℝ))
          (β1 : (Option (pairArgmaxSet Gstar.f) → ℝ) → Fin J → ℝ)
          (σ2 : Kernel (ℝ × Fin J) (D'' → ℝ)) (β2 : (D'' → ℝ) → Fin J → ℝ),
          IsImitationEq G1 σ1 β1 → IsImitationEq G2 σ2 β2 →
            eqReceiverPayoff G2 ur σ2 β2 < eqReceiverPayoff G1 ur σ1 β1) :=
  uniformCounterexample.{0, 0}
