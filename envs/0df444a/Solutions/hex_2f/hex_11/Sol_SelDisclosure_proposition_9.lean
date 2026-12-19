-- Prove2me | solution 1 for SelDisclosure.proposition_9
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:09.979649+00:00
-- url     : https://prove2.me/submissions/dd67cb17-62f4-414b-9d24-47c793561511

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor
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
private abbrev X := ULift.{u} (Fin 3)
private abbrev M := X.{u} → ℝ

private def price (q x : ℝ) :=
  if 0 < x then (if x < 1/2 then (1-x) / ((1-x) + 2*q*(1-2*x)) else 1) else 0

private theorem rangeP {q : ℝ} (hq : 0 < q) (x : ℝ) :
    0 ≤ price q x ∧ price q x ≤ 1 ∧ (0 < x → 0 < price q x) := by
  unfold price
  split_ifs with hx hx'
  · have ha : 0 < 1-x := by linarith
    have hb : 0 < 1-2*x := by linarith
    have hc := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hq) hb
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith), fun _ => by positivity⟩
  · norm_num
  · simp [hx]

private theorem monoP {q : ℝ} (hq : 0 < q) : Monotone (price q) := by
  intro x y h
  by_cases hx : 0 < x
  · by_cases hy : y < 1/2
    · have hx' := h.trans_lt hy
      have hy' := hx.trans_le h
      have pos (z : ℝ) (hz : z < 1/2) : 0 < 1-z+2*q*(1-2*z) :=
        add_pos (by linarith) (mul_pos (mul_pos (by norm_num) hq) (by linarith))
      rw [price,price,if_pos hx,if_pos hx',if_pos hy',if_pos hy,div_le_div_iff₀ (pos x hx') (pos y hy)]
      nlinarith [mul_le_mul_of_nonneg_left h hq.le]
    · have hp : price q y = 1 := by rw [price,if_pos (hx.trans_le h),if_neg hy]
      rw [hp]; exact (rangeP hq _).2.1
  · rw [price, if_neg hx]; exact (rangeP hq _).1

private def prior (q : ℝ) (i : Fin 3) : ℝ := if i = 0 then q/4 else if i = 1 then (3-q)/4 else 1/4
private def model (q : ℝ) (hq : q ∈ Set.Ioc (0 : ℝ) 3) : Game 3 X.{u} where
  θ := fun i => if i = 0 then 0 else 1
  θ_mono := by intro i j h; fin_cases i <;> fin_cases j <;> simp +decide at *
  prior := prior q
  prior_nonneg := by intro i; unfold prior; split_ifs <;> linarith [hq.1,hq.2]
  prior_sum := by simp +decide [prior,Fin.sum_univ_three]; ring
  f := fun i d => if i = 0 then (if d.down = 1 then 0 else 1/2) else if d.down = i then 1 else 0
  f_nonneg := by intro i d; split_ifs <;> norm_num
  f_sum := by
    intro i
    refine (Fintype.sum_equiv Equiv.ulift _ (fun d => if i = 0 then
      (if d = (1 : Fin 3) then (0 : ℝ) else 1/2) else if d = i then 1 else 0) (fun _ => rfl)).trans ?_
    fin_cases i <;> simp +decide [Fin.sum_univ_three] <;> norm_num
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

variable {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 3)

private theorem mainData : MainTextData (model.{u} q hq) := by
  refine ⟨g, fun _ => rfl, ?_, by simp [g], gd⟩
  exact (show Continuous (fun x : ℝ => 2 - 2*x) by fun_prop).continuousOn.congr
    (fun _ hx => Set.indicator_of_mem hx _)

private def belief (q : ℝ) (m : M.{u}) (j : Fin 3) : ℝ :=
  if j = 2 then price q (m ⟨2⟩) else if j = 1 then 0 else 1 - price q (m ⟨2⟩)

private theorem bm (j : Fin 3) : Measurable (fun m : M.{u} => belief q m j) := by
  have mp : Measurable (price q) := by
    apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
    · apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
    · exact measurable_const
  fin_cases j <;> simp +decide [belief]
  all_goals first | exact mp.comp (measurable_pi_apply _) |
    exact measurable_const.sub (mp.comp (measurable_pi_apply _))

private theorem val (m : M.{u}) : postMean (model.{u} q hq) (belief q) m = price q (m ⟨2⟩) := by
  simp +decide [postMean,model,belief,Fin.sum_univ_three]

private def report (t : T) : M.{u} := fun d =>
  if d.down = 1 then (if t.2 = 1 then t.1 else 0)
  else if d.down = 2 then (if t.2 = 0 then t.1/2 else if t.2 = 2 then t.1 else 0) else 0

private theorem rm : Measurable report.{u} := by
  apply measurable_pi_lambda
  intro d
  have hs (i : Fin 3) : MeasurableSet {t : T | t.2 = i} :=
    measurable_snd (measurableSet_singleton _)
  apply Measurable.ite (MeasurableSet.const _)
  · exact Measurable.ite (hs 1) measurable_fst measurable_const
  apply Measurable.ite (MeasurableSet.const _)
  · exact Measurable.ite (hs 0) (measurable_fst.div_const _)
      (Measurable.ite (hs 2) measurable_fst measurable_const)
  exact measurable_const

private def σ := Kernel.deterministic _ rm.{u}

private theorem valid (t : T) (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    CanSend (dataset (model.{u} q hq) t) (report t) ∧
    report.{u} t ⟨2⟩ = dataset (model.{u} q hq) t ⟨2⟩ ∧
    report.{u} t ∈ completeDatasets (model q hq) := by
  rcases t with ⟨x,i⟩
  have hx : 0 ≤ x := ht.1
  have hx' : x ≤ 1 := ht.2
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨d⟩; fin_cases d <;> fin_cases i <;> simp +decide [report] <;> linarith
  · rintro ⟨d⟩; fin_cases d <;> fin_cases i <;> simp +decide [dataset,report,model] <;> linarith
  · fin_cases i <;> simp +decide [dataset,report,model,div_eq_mul_inv]
  · fin_cases i
    · refine ⟨x/2,⟨by linarith,by linarith⟩,2,?_⟩
      ext ⟨d⟩; fin_cases d <;> simp +decide [dataset,model,report]
    · refine ⟨x,ht,1,?_⟩
      ext ⟨d⟩; fin_cases d <;> simp +decide [dataset,model,report]
    · refine ⟨x,ht,2,?_⟩
      ext ⟨d⟩; fin_cases d <;> simp +decide [dataset,model,report]

private instance finiteTypes (G : Game 3 X.{u}) : IsFiniteMeasure (typeLaw G) := by
  constructor
  rw [typeLaw, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  have := isFiniteMeasure_withDensity_ofReal (G.g_integrable j).hasFiniteIntegral
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private def scale (i : Fin 3) : ℝ := if i = 0 then 2 else 1
private def wt (q : ℝ) (i : Fin 3) (x : ℝ) := prior q i * scale i * g (scale i * x)
private def point (i : Fin 3) (x : ℝ) : T × M.{u} := ((scale i * x,i),report (scale i * x,i))
private theorem gm : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Icc

private theorem integrate (F : T × M.{u} → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂jointLaw (model q hq) σ =
      ∫⁻ x : ℝ, ∑ i, ENNReal.ofReal (wt q i x) * F (point i x) := by
  have hg : Measurable (fun t => (t,report.{u} t)) := measurable_id.prodMk rm
  have hi (i : Fin 3) : Measurable (fun x : ℝ => ENNReal.ofReal (wt q i x) * F (point i x)) := by
    have hp : Measurable (point.{u} i) := hg.comp (by fun_prop : Measurable (fun x => (scale i * x,i)))
    exact Measurable.mul (Measurable.ennreal_ofReal (measurable_const.mul (gm.comp (by fun_prop)))) (hF.comp hp)
  rw [jointLaw,σ, Measure.compProd_deterministic,lintegral_map hF hg,typeLaw,
    lintegral_finsetSum_measure, lintegral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hg' : Measurable (fun t => F (t,report t)) := hF.comp hg
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hg' (by fun_prop)]
  let f := fun x : ℝ => ENNReal.ofReal (g x) * F ((x,i), report (x,i))
  have hfi : Measurable f := gm.ennreal_ofReal.mul (hg'.comp (by fun_prop : Measurable (fun x : ℝ => (x,i))))
  have hs : 0 < scale i := by unfold scale; split <;> norm_num
  have he : ∫⁻ x, f x = ENNReal.ofReal (scale i) * ∫⁻ x, f (scale i * x) := by
    have hv := Real.smul_map_volume_mul_left hs.ne'
    rw [abs_of_pos hs] at hv
    rw [← lintegral_map hfi (by fun_prop : Measurable (fun x : ℝ => scale i*x))]
    simpa [lintegral_smul_measure,smul_eq_mul] using (congrArg (fun μ => ∫⁻ x, f x ∂μ) hv.symm)
  change ENNReal.ofReal (prior q i) * (∫⁻ x, F ((x,i),report (x,i)) ∂volume.withDensity (fun x => ENNReal.ofReal (g x))) = _
  have hf' : Measurable (fun x => F ((x,i),report (x,i))) :=
    hg'.comp (by fun_prop : Measurable (fun x : ℝ => (x,i)))
  rw [lintegral_withDensity_eq_lintegral_mul _ gm.ennreal_ofReal hf']
  change ENNReal.ofReal (prior q i) * (∫⁻ x, f x) = _
  have hh : Measurable (fun x : ℝ => f (scale i*x)) := hfi.comp (by fun_prop)
  rw [he, ← mul_assoc, ← lintegral_const_mul _ hh]
  apply lintegral_congr
  intro x
  have hp : 0 ≤ prior q i := (model.{u} q hq).prior_nonneg i
  unfold wt f point
  rw [ENNReal.ofReal_mul (mul_nonneg hp hs.le), ENNReal.ofReal_mul hp]
  simp only [mul_assoc]

include hq in
private theorem pairBalance {x : ℝ} (hx : x ≠ 0) (j : Fin 3) :
    (wt q 0 x + wt q 2 x) * belief q (point.{u} 2 x).2 j =
      (if j = 0 then wt q 0 x else 0) + (if j = 2 then wt q 2 x else 0) := by
  by_cases hx0 : 0 < x
  · by_cases hx1 : x < 1/2
    · have h0 : 2*x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have h2 : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have hh : 0 < (1-x)+2*q*(1-2*x) :=
        add_pos (by linarith) (mul_pos (mul_pos (by norm_num) hq.1) (by linarith))
      have hs : wt q 0 x + wt q 2 x = ((1-x)+2*q*(1-2*x))/2 := by
        simp +decide [wt,prior,scale,g, Set.indicator_of_mem h0, Set.indicator_of_mem h2]; ring
      have ht : (wt q 0 x + wt q 2 x) * price q x = wt q 2 x := by
        rw [hs, price, if_pos hx0, if_pos hx1, div_mul_eq_mul_div,
          mul_div_cancel₀ _ hh.ne']
        simp +decide [wt,prior,scale,g,Set.indicator_of_mem h2]; ring
      fin_cases j <;> simp +decide [belief,point,report,scale,hx0,mul_sub,ht] <;> linarith
    · have hg : g (2*x) = 0 := by
        by_cases he : 2*x = 1
        · simp [he,g]
        · have hn : 2*x ∉ Set.Icc (0:ℝ) 1 := by intro h; linarith [lt_of_le_of_ne h.2 he]
          exact Set.indicator_of_notMem hn _
      rw [one_div] at hx1
      fin_cases j <;> simp +decide [wt,scale,hg,belief,point,report,price,hx0,hx1]
  · have hg (i : Fin 3) : wt q i x = 0 := by
      have hz : scale i * x ∉ Set.Icc (0:ℝ) 1 := by
        have ht := lt_of_le_of_ne (le_of_not_gt hx0) hx
        intro h; have hn := h.1; unfold scale at hn; split at hn <;> linarith
      simp [wt,g,hz]
    simp [hg]

private theorem bayes (hzq : q = 3) : BayesConsistent (model.{u} q hq) σ (belief q) := by
  classical
  refine ⟨bm,?_⟩
  intro j A hA
  let B : Set (T × M.{u}) := {p | p.1.2 = j ∧ p.2 ∈ A}
  have hb : MeasurableSet B := (measurable_fst (measurable_snd (measurableSet_singleton _))).inter
    (measurable_snd hA)
  let F : T × M.{u} → ℝ≥0∞ := fun p => A.indicator (fun m => ENNReal.ofReal (belief q m j)) p.2
  have hm : Measurable F := ((bm j).ennreal_ofReal.indicator hA).comp measurable_snd
  change jointLaw (model.{u} q hq) σ B = _
  rw [← lintegral_indicator_one hb, integrate hq (B.indicator 1) (measurable_const.indicator hb),
    ← lintegral_indicator hA,msgLaw,lintegral_map ((bm j).ennreal_ofReal.indicator hA) measurable_snd]
  change _ = ∫⁻ p, F p ∂jointLaw (model q hq) σ
  rw [integrate hq F hm]
  apply lintegral_congr_ae
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  have same : (point.{u} 0 x).2 = (point.{u} 2 x).2 := by
    ext ⟨d⟩; fin_cases d <;> simp +decide [point,scale,report] <;> ring
  have wn (i : Fin 3) : 0 ≤ wt q i x := by
    have hp : 0 ≤ prior q i := (model.{u} q hq).prior_nonneg i
    have hs : 0 ≤ scale i := by unfold scale; split <;> norm_num
    exact mul_nonneg (mul_nonneg hp hs) ((model.{u} q hq).g_nonneg i _)
  have hp := congrArg ENNReal.ofReal (pairBalance.{u} hq hx j)
  rw [ENNReal.ofReal_mul (add_nonneg (wn _) (wn _)), ENNReal.ofReal_add (wn _) (wn _),
    ENNReal.ofReal_add (by split <;> simp [wn]) (by split <;> simp [wn]), add_mul] at hp
  simp only [Fin.sum_univ_three, F, B, Set.indicator,Set.mem_ofPred_eq, Pi.one_apply, same]
  rw [show (point.{u} 0 x).1.2 = 0 by rfl,show (point.{u} 1 x).1.2 = 1 by rfl,
      show (point.{u} 2 x).1.2 = 2 by rfl]
  conv_lhs => rw [add_right_comm]
  conv_rhs => rw [add_right_comm]
  apply congrArg₂ (· + ·)
  · by_cases h2 : (point.{u} 2 x).2 ∈ A
    · fin_cases j <;> simpa +decide [h2] using hp.symm
    · simp [h2]
  · simp +decide [wt,prior,hzq]

private theorem qq : (3:ℝ) ∈ Set.Ioc (0:ℝ) 3 := by norm_num
private def ix (b : Bool) (i : Fin 3) : Fin 3 := if b ∧ i = 1 then 2 else i
private def G (b : Bool) : Game 3 X.{u} :=
  { model.{u} 3 qq with
    f := fun i => (model.{u} 3 qq).f (ix b i)
    f_nonneg := fun i => (model.{u} 3 qq).f_nonneg (ix b i)
    f_sum := fun i => (model.{u} 3 qq).f_sum (ix b i) }

private theorem baseData : MainTextData (G.{u} true) := mainData.{u} qq

private def r (b : Bool) (t : T) : M.{u} := report (t.1,ix b t.2)
private theorem mr (b : Bool) : Measurable (r.{u} b) :=
  rm.comp (measurable_fst.prodMk ((measurable_of_finite (ix b)).comp measurable_snd))
private def send (b : Bool) := Kernel.deterministic _ (mr.{u} b)
private instance (b : Bool) : IsMarkovKernel (send.{u} b) := by unfold send; infer_instance

private theorem law (b : Bool) : jointLaw (G.{u} b) (send b) = jointLaw (model 3 qq) σ := by
  have : IsMarkovKernel σ.{u} := by unfold σ; infer_instance
  apply Measure.compProd_congr
  rw [EventuallyEq,typeLaw,ae_finsetSum_measure_iff]
  intro i _
  by_cases hi : i = 1
  · simp [hi,G,model,prior]
  apply Measure.ae_smul_measure
  have hx : ∀ᵐ t ∂(volume.withDensity (fun x => ENNReal.ofReal ((G.{u} b).g i x))).map
      (fun x => (x,i)), t.2 = i := by
    rw [ae_map_iff (by fun_prop) (show MeasurableSet {t : T | t.2 = i} from
      measurable_snd (measurableSet_singleton i))]
    simp
  filter_upwards [hx] with t ht
  simp [send,σ,Kernel.deterministic_apply,r,ix,ht,hi]
  rw [← ht]

private theorem endpoint (b : Bool) (t : T) (ht : t.1 ∈ Set.Icc (0:ℝ) 1) :
    outcomeAt (G.{u} b) (belief 3) (dataset (G b) t) = price 3 (dataset (G.{u} b) t ⟨2⟩) ∧
      CanSend (dataset (G.{u} b) t) (r b t) ∧ r.{u} b t ∈ completeDatasets (G b) ∧
      ∀ m, CanSend (dataset (G.{u} b) t) m →
        postMean (G.{u} b) (belief 3) m ≤ postMean (G.{u} b) (belief 3) (r.{u} b t) := by
  have hv := valid.{u} qq (t.1,ix b t.2) ht
  have hval : postMean (G.{u} b) (belief 3) (r.{u} b t) = price 3 (dataset (G.{u} b) t ⟨2⟩) := by
    change postMean (model.{u} 3 qq) (belief 3) (report.{u} (t.1,ix b t.2)) = _
    rw [val, hv.2.1]; rfl
  have best (m : M.{u}) (hm : CanSend (dataset (G b) t) m) :
      postMean (G.{u} b) (belief 3) m ≤ postMean (G.{u} b) (belief 3) (r.{u} b t) := by
    rw [hval]
    exact (val qq m).trans_le (monoP qq.1 (hm.2 _))
  refine ⟨?_,hv.1,?_,best⟩
  · rw [← hval]
    apply IsGreatest.csSup_eq
    refine ⟨⟨_,hv.1,rfl⟩,?_⟩
    rintro _ ⟨m,hm,rfl⟩; exact best _ hm
  · rcases t with ⟨x,i⟩
    have hx : 0 ≤ x := ht.1
    have hx' : x ≤ 1 := ht.2
    by_cases hi : i = 0
    · subst i
      refine ⟨x/2,⟨by linarith,by linarith⟩,2,?_⟩
      ext ⟨d⟩; fin_cases d <;> simp +decide [r,ix,report,dataset,G,model]
    · refine ⟨x,ht,i,?_⟩
      ext ⟨d⟩; fin_cases d <;> fin_cases i <;> cases b <;>
        simp +decide [r,ix,report,dataset,G,model] at hi ⊢

private theorem eqm (b : Bool) : IsImitationEq (G.{u} b) (send b) (belief 3) := by
  refine ⟨⟨inferInstance,?_,?_,?_⟩,?_⟩
  · intro m
    have hw := rangeP qq.1 (m ⟨2⟩)
    constructor
    · intro j; unfold belief; split_ifs <;> linarith [hw.1,hw.2.1]
    · simp +decide [belief,Fin.sum_univ_three]
  · unfold BayesConsistent msgLaw
    rw [law]
    exact bayes qq rfl
  · intro t ht
    have he := endpoint.{u} b t ht
    rw [send,Kernel.deterministic_apply,Measure.dirac_apply]
    exact Set.indicator_of_notMem (not_not.mpr ⟨he.2.1,he.2.2.2⟩) _
  · intro t ht
    have he := endpoint.{u} b t ht
    rw [send,Kernel.deterministic_apply,he.1]
    refine ⟨by rw [Measure.dirac_apply]; exact Set.indicator_of_notMem (not_not.mpr he.2.2.1) _,?_,?_⟩
    · intro h
      have hn : r.{u} b t ≠ dataset (G b) t := by
        intro he'
        have hh := congrFun he' ⟨0⟩
        rcases t with ⟨x,i⟩
        have hex := (rangeP qq.1 (dataset (G.{u} b) (x,i) ⟨2⟩)).2.1
        fin_cases i <;> cases b <;> simp +decide [G,model,ix,r,report,dataset] at hh h hex <;>
          first | linarith | (subst x; norm_num [price] at h)
      rw [Measure.dirac_apply,Set.indicator_of_mem]; simp; exact hn
    · intro h
      congr 1
      rcases t with ⟨x,i⟩
      have hx : 0 ≤ x := ht.1
      by_cases hi : i = 0
      · subst i
        have hz : x = 0 := by
          by_contra hn
          have hx' := lt_of_le_of_ne hx (Ne.symm hn)
          have hp := (rangeP qq.1 (x * 2⁻¹)).2.2 (by positivity)
          simp +decide [G,model,ix,dataset,hp] at h
        subst x
        ext ⟨d⟩; fin_cases d <;> simp +decide [G,model,dataset,r,ix,report]
      · ext ⟨d⟩; fin_cases d <;> fin_cases i <;> cases b <;>
          simp +decide [r,ix,report,dataset,G,model] at hi ⊢

private def util (a t : ℝ) := -(a - t)^2
private theorem proper (G : Game 3 X.{u}) : IsReceiverUtility G util := by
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

private theorem payoff (b : Bool) : eqReceiverPayoff (G.{u} b) util (send b) (belief 3) =
    ∫ t, util (price 3 (if t.2 = 0 then t.1/2 else if t.2 = 2 then t.1 else 0))
      (if t.2 = 0 then 0 else 1) ∂typeLaw (model.{0} 3 qq) := by
  have hg : Measurable (fun t => (t, report.{u} t)) := measurable_id.prodMk rm
  have hm : Measurable (postMean (G.{u} b) (belief 3)) := by
    unfold postMean
    exact Finset.measurable_fun_sum _ (fun i _ => (bm i).mul measurable_const)
  have hf : Measurable (fun p : T × M.{u} => util (postMean (G.{u} b) (belief 3) p.2)
        ((G.{u} b).θ p.1.2)) := by
    unfold util
    exact (((hm.comp measurable_snd).sub ((measurable_of_finite (G.{u} b).θ).comp
      (measurable_snd.comp measurable_fst))).pow_const 2).neg
  rw [eqReceiverPayoff,law,jointLaw,σ,Measure.compProd_deterministic,
    integral_map hg.aemeasurable hf.aestronglyMeasurable]
  change (∫ t, util (postMean (model.{u} 3 qq) (belief 3) (report.{u} t)) _ ∂typeLaw (model.{0} 3 qq)) = _
  apply integral_congr_ae
  filter_upwards with t
  rw [val]
  simp +decide [G,model,report]

universe v

private theorem top1 : distFactor (G.{u} false).f 0 1 = ⊤ := by
  apply top_unique
  apply le_iSup_of_le (ULift.up 1)
  simp +decide [G,model,ix,ENNReal.div_zero]

private theorem inc : distFactor (G.{u} true).f 0 1 < distFactor (G.{v} false).f 0 1 := by
  rw [top1]
  apply lt_of_le_of_lt (b := 2) _ (by norm_num)
  apply iSup_le
  rintro ⟨d⟩
  fin_cases d <;> simp +decide [G,model,ix,ENNReal.ofReal_div_of_pos] <;> norm_num

private theorem weak (j k : Fin 3) (hj : j < k) :
    distFactor (G.{u} true).f j k ≤ distFactor (G.{v} false).f j k := by
  fin_cases j <;> fin_cases k <;> simp +decide at hj
  · exact inc.le
  · apply iSup_le
    intro x
    apply le_iSup_of_le (ULift.up x.down)
    simp +decide [G,model,ix]
  · apply le_iSup_of_le (ULift.up 2)
    simp +decide [G,model,ix,ENNReal.div_zero]

private theorem imitates : 0 < typeLaw (G.{u} true) {t : T | t.2 = 0 ∧ t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    send true t {m | ∃ y ∈ Set.Icc (0:ℝ) 1, m = dataset (G.{u} true) (y,1) ∧
      m ≠ dataset (G true) t} ≠ 0} := by
  let S := {t : T | t.2 = 0 ∧ t.1 ∈ Set.Ioc (0:ℝ) 1}
  have hs : MeasurableSet S := (measurable_snd (measurableSet_singleton _)).inter
    (measurable_fst measurableSet_Ioc)
  have hp : 0 < typeLaw (G.{u} true) S := by
    rw [typeLaw, Measure.finsetSum_apply]
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ 0))
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) hs]
    change 0 < ENNReal.ofReal (prior 3 0) * (volume.withDensity (fun x => ENNReal.ofReal (g x)))
      ((fun x => (x,(0:Fin 3))) ⁻¹' S)
    have he : (fun x => (x,(0:Fin 3))) ⁻¹' S = Set.Ioc (0:ℝ) 1 := by ext; simp [S]
    rw [he,withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal gi.integrableOn
      (Eventually.of_forall ((model.{u} 3 qq).g_nonneg 0)),← integral_Icc_eq_integral_Ioc]
    have hh : ∫ x in Set.Icc (0:ℝ) 1, g x = 1 := by
      rw [← integral_indicator measurableSet_Icc]
      simpa [g,Set.indicator_indicator] using gt
    rw [hh]; norm_num [prior]
  apply hp.trans_le
  apply measure_mono
  rintro ⟨x,i⟩ ⟨hi,hx⟩
  change i = 0 at hi; subst i
  have h0 : 0 < x := hx.1
  have h1 : x ≤ 1 := hx.2
  refine ⟨rfl, Set.Ioc_subset_Icc_self hx,?_⟩
  rw [send,Kernel.deterministic_apply,Measure.dirac_apply,Set.indicator_of_mem]
  · simp
  refine ⟨x/2,⟨by linarith,by linarith⟩,?_,?_⟩
  · ext ⟨d⟩; fin_cases d <;> simp +decide [r,ix,G,model,report,dataset]
  · intro he; have h' := congrFun he ⟨0⟩
    simp +decide [r,ix,G,model,report,dataset] at h'; linarith

private theorem uniformCounterexample : ¬ (∀ {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] (G : Game J D)
    (G' : Game J D') (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β'),
    ((∀ j k : Fin J, j < k → distFactor G.f j k ≤ distFactor G'.f j k) →
      eqReceiverPayoff G ur σ β ≤ eqReceiverPayoff G' ur σ' β') ∧
    ((∀ j k : Fin J, j < k → distFactor G.f j k ≤ distFactor G'.f j k) →
      (∃ j k : Fin J, distFactor G.f j k < distFactor G'.f j k ∧
        0 < typeLaw G {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
          σ t {m | ∃ μ' ∈ Set.Icc (0 : ℝ) 1, m = dataset G (μ', k) ∧ m ≠ dataset G t} ≠ 0}) →
      eqReceiverPayoff G ur σ β < eqReceiverPayoff G' ur σ' β')) := by
  intro h
  have bad := (h (G true) (G false) baseData rfl rfl rfl util (proper _) _ _ (eqm true)
    _ _ (eqm false)).2 weak ⟨0,1,inc,imitates⟩
  rw [payoff, payoff] at bad
  exact lt_irrefl _ bad

-- Fix the universe for the platform’s closed contradiction check.
theorem solution : ¬ (∀ {J : ℕ} {D D' : Type} [Fintype D] [Fintype D'] (G : Game J D)
    (G' : Game J D') (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β'),
    ((∀ j k : Fin J, j < k → distFactor G.f j k ≤ distFactor G'.f j k) →
      eqReceiverPayoff G ur σ β ≤ eqReceiverPayoff G' ur σ' β') ∧
    ((∀ j k : Fin J, j < k → distFactor G.f j k ≤ distFactor G'.f j k) →
      (∃ j k : Fin J, distFactor G.f j k < distFactor G'.f j k ∧
        0 < typeLaw G {t : ℝ × Fin J | t.2 = j ∧ t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
          σ t {m | ∃ μ' ∈ Set.Icc (0 : ℝ) 1, m = dataset G (μ', k) ∧ m ≠ dataset G t} ≠ 0}) →
      eqReceiverPayoff G ur σ β < eqReceiverPayoff G' ur σ' β')) :=
  uniformCounterexample.{0, 0}
