-- Prove2me | solution 1 for NodeStableProj.Main.claim_3_8_of_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:55:15.722509+00:00
-- url     : https://prove2.me/submissions/0b1e7ef6-68ad-447e-816a-1a042628f51a

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_9b.hex_f5.Def_NodeStableProj_Main_Stability
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent

section
open MeasureTheory Set

namespace NodeStableProj.Dev.Lap
open PrivLearn.Generic

lemma lap_Ici (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Ici t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  unfold laplace
  rw [withDensity_apply _ measurableSet_Ici]
  have e : ∀ x ∈ Ici t, ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) =
      ENNReal.ofReal (Real.exp ((-(1/b)) * x) / (2 * b)) := by
    intro x hx
    rw [abs_of_nonneg (ht.trans hx)]; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ici e]
  have hneg : -(1/b) < 0 := by rw [neg_lt_zero]; positivity
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_mul_Ioi hneg]
    congr 1
    have : (-(1/b)) * t = -t / b := by ring
    rw [this]
    field_simp
  · exact (integrableOn_exp_mul_Ioi hneg t).div_const _
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma lap_Iic (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Iic (-t)) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  rw [← lap_Ici b t hb ht]
  unfold laplace
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ici]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) (Ici t)
  simp only [abs_neg] at this
  rw [← this]
  congr 2
  ext x; simp

lemma lap_prob (b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (laplace b) := by
  constructor
  have h1 : (Iio (0:ℝ)) ∪ Ici 0 = univ := Iio_union_Ici
  rw [← h1, measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
  have h2 : laplace b (Iio 0) = laplace b (Iic (-0)) := by
    rw [neg_zero]
    have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
    exact measure_congr Iio_ae_eq_Iic
  rw [h2, lap_Iic b 0 hb le_rfl, lap_Ici b 0 hb le_rfl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp
  norm_num

end NodeStableProj.Dev.Lap
end

section
open MeasureTheory

namespace NodeStableProj.Dev.Proj
open NodeStableProj.Main

lemma inc_count (τ : ℝ) (noise : ℕ → ℝ) (b : ℝ) (d : Detector) :
    (d.increment τ noise b).count = if d.flag then d.count else d.count + b := by
  unfold Detector.increment; split_ifs <;> simp_all

lemma inc_flag_true (τ : ℝ) (noise : ℕ → ℝ) (b : ℝ) (d : Detector) (h : d.flag = true) :
    (d.increment τ noise b).flag = true := by
  unfold Detector.increment; simp [h]

noncomputable def addB (G : Graph) (st : Alg1State) (a b : ℕ) : Bool :=
  decide (s(a, b) ∈ G.E) && !(st.det a).flag && !(st.det b).flag

lemma step_H (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) :
    (alg1Step D Dhat G ν st (a, b)).H = if addB G st a b then insert s(a, b) st.H else st.H := rfl

lemma step_det_a (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) (hab : a ≠ b) :
    (alg1Step D Dhat G ν st (a, b)).det a =
      (st.det a).increment (((D : ℝ) + Dhat) / 2) (ν a) (if addB G st a b then 1 else 0) := by
  show Function.update (Function.update st.det a _) b _ a = _
  rw [Function.update_of_ne hab, Function.update_self]; rfl

lemma step_det_b (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) :
    (alg1Step D Dhat G ν st (a, b)).det b =
      (st.det b).increment (((D : ℝ) + Dhat) / 2) (ν b) (if addB G st a b then 1 else 0) := by
  show Function.update (Function.update st.det a _) b _ b = _
  rw [Function.update_self]; rfl

lemma step_det_other (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b w : ℕ)
    (ha : w ≠ a) (hb : w ≠ b) : (alg1Step D Dhat G ν st (a, b)).det w = st.det w := by
  show Function.update (Function.update st.det a _) b _ w = _
  rw [Function.update_of_ne hb, Function.update_of_ne ha]

lemma lexPairs_lt (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) : p.1 < p.2 := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, _, v, ⟨_, huv⟩, rfl⟩ := hp
  exact huv

lemma lexPairs_nodup (V : Finset ℕ) : (lexPairs V).Nodup := by
  unfold lexPairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (f := fun v : ℕ => (_, v)) (fun x y h => by simpa using h)
    exact (Finset.sort_nodup _ _).filter _
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x _ y _ hxy
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro p ⟨v, _, rfl⟩ ⟨w, _, hw⟩
    have := congrArg Prod.fst hw
    simp only at this
    exact hxy this.symm

end NodeStableProj.Dev.Proj
end

section
open MeasureTheory Set
open NodeStableProj.Main PrivLearn.Generic
open scoped ENNReal

namespace NodeStableProj.Dev.SVT

/-! ### Law of `lapInv` -/

lemma measurable_lapInv (b : ℝ) : Measurable (fun u : unitInterval => lapInv b u) := by
  unfold lapInv
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) ?_ ?_
  · exact (Real.measurable_log.comp (measurable_subtype_coe.const_mul 2)).const_mul b
  · exact ((Real.measurable_log.comp
      ((measurable_subtype_coe.const_sub 1).const_mul 2)).const_mul b).neg

lemma lap_cdf (b t : ℝ) (hb : 0 < b) :
    laplace b (Iic t) = ENNReal.ofReal
      (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
  have := NodeStableProj.Dev.Lap.lap_prob b hb
  split_ifs with h
  · have h1 := NodeStableProj.Dev.Lap.lap_Iic b (-t) hb (by linarith)
    simpa using h1
  · have ht : 0 ≤ t := not_lt.1 h
    have h1 : laplace b (Ioi t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
      have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
      rw [measure_congr Ioi_ae_eq_Ici]
      exact NodeStableProj.Dev.Lap.lap_Ici b t hb ht
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, h1,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

lemma lapInv_le_iff (b t u : ℝ) (hb : 0 < b) (h0 : 0 < u) (h1 : u < 1) :
    lapInv b u ≤ t ↔
      u ≤ (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
  have key1 : u < 1 / 2 → (lapInv b u ≤ t ↔ u ≤ Real.exp (t / b) / 2) := by
    intro h
    have e : b * Real.log (2 * u) ≤ t ↔ Real.log (2 * u) ≤ t / b := by
      rw [le_div_iff₀ hb, mul_comm]
    rw [lapInv, if_pos h, e, Real.log_le_iff_le_exp (by linarith)]
    constructor <;> intro <;> linarith
  have key2 : ¬ u < 1 / 2 → (lapInv b u ≤ t ↔ u ≤ 1 - Real.exp (-t / b) / 2) := by
    intro h
    have e : -(b * Real.log (2 * (1 - u))) ≤ t ↔ -t / b ≤ Real.log (2 * (1 - u)) := by
      rw [div_le_iff₀ hb]
      constructor <;> intro <;> nlinarith
    rw [lapInv, if_neg h, e, Real.le_log_iff_exp_le (by linarith)]
    constructor <;> intro <;> linarith
  split_ifs with ht
  · have he : Real.exp (t / b) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos ht hb
    by_cases h : u < 1 / 2
    · exact key1 h
    · rw [key2 h]
      have : 1 < Real.exp (-t / b) := by
        rw [Real.one_lt_exp_iff]; exact div_pos (by linarith) hb
      constructor <;> intro <;> linarith [not_lt.1 h]
  · have he : Real.exp (-t / b) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) hb.le
    by_cases h : u < 1 / 2
    · rw [key1 h]
      have : 1 ≤ Real.exp (t / b) := by
        rw [Real.one_le_exp_iff]; exact div_nonneg (not_lt.1 ht) hb.le
      constructor <;> intro <;> linarith
    · exact key2 h

lemma map_lapInv (b : ℝ) (hb : 0 < b) :
    (volume : Measure unitInterval).map (fun u : unitInterval => lapInv b u) = laplace b := by
  have := NodeStableProj.Dev.Lap.lap_prob b hb
  have hp : IsProbabilityMeasure ((volume : Measure unitInterval).map (fun u : unitInterval => lapInv b u)) :=
    Measure.isProbabilityMeasure_map (measurable_lapInv b).aemeasurable
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  rw [Measure.map_apply (measurable_lapInv b) measurableSet_Iic, lap_cdf b t hb]
  set F := (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) with hF
  have hF01 : 0 ≤ F ∧ F ≤ 1 := by
    rw [hF]
    split_ifs with ht
    · have : Real.exp (t / b) < 1 := by
        rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos ht hb
      constructor
      · positivity
      · linarith
    · have : Real.exp (-t / b) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) hb.le
      have := Real.exp_pos (-t / b)
      constructor <;> linarith
  have hae : ((fun u : unitInterval => lapInv b u) ⁻¹' Iic t : Set unitInterval)
      =ᵐ[volume] (Iic (⟨F, hF01⟩ : unitInterval) : Set unitInterval) := by
    have h0 : ∀ᵐ u : unitInterval ∂volume, u ≠ 0 := by
      simp [ae_iff, measure_singleton]
    have h1 : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h0, h1] with u hu0 hu1
    have a : (0:ℝ) < u := lt_of_le_of_ne u.2.1 (fun h => hu0 (Subtype.ext h.symm))
    have c : (u:ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))
    exact propext (lapInv_le_iff b t u hb a c)
  rw [measure_congr hae, unitInterval.volume_Iic]

/-! ### Shifting a product of Laplace laws -/

/-! ### Marginals of the tape -/

noncomputable def scale (εt : ℝ) (k : ℕ) : ℝ := if k = 0 then 2 / εt else 4 / εt

lemma scale_pos (εt : ℝ) (h : 0 < εt) (k : ℕ) : 0 < scale εt k := by
  unfold scale; split_ifs <;> positivity

noncomputable def noise (εt : ℝ) (n : ℕ) (ω : ℕ → unitInterval) : Fin n → ℝ :=
  fun i => lapInv (scale εt i) (ω i)

lemma measurable_noise (εt : ℝ) (n : ℕ) : Measurable (noise εt n) :=
  measurable_pi_lambda _ fun i => (measurable_lapInv _).comp (measurable_pi_apply _)

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

lemma map_noise (εt : ℝ) (h : 0 < εt) (n : ℕ) :
    tapeLaw.map (noise εt n) = Measure.pi (fun i : Fin n => laplace (scale εt i)) := by
  have hr : tapeLaw.map (fun ω (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => (volume : Measure unitInterval)) := by
    refine (Measure.pi_eq (fun t ht => ?_)).symm
    have hm : Measurable (fun (ω : ℕ → unitInterval) (i : Fin n) => ω i) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
    let u : ℕ → Set unitInterval := fun k => if hk : k < n then t ⟨k, hk⟩ else univ
    have e : (fun (ω : ℕ → unitInterval) (i : Fin n) => ω i) ⁻¹' (univ.pi t) =
        Set.pi (Finset.range n) u := by
      ext ω
      simp only [mem_preimage, mem_univ_pi, Set.mem_pi, Finset.coe_range, mem_Iio]
      constructor
      · intro H k hk
        simp only [u, dif_pos hk]
        exact H ⟨k, hk⟩ (mem_univ _)
      · intro H i _
        have := H i i.2
        simpa [u, i.2] using this
    rw [e, tapeLaw, Measure.infinitePi_pi]
    · rw [← Fin.prod_univ_eq_prod_range (fun k => (volume : Measure unitInterval) (u k))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [u, i.2]
    · intro k hk
      simp only [u, dif_pos (Finset.mem_range.1 hk)]
      exact ht _
  have hm : ∀ i : Fin n, Measurable (fun u : unitInterval => lapInv (scale εt i) u) :=
    fun i => measurable_lapInv _
  have : ∀ i : Fin n, IsProbabilityMeasure
      ((volume : Measure unitInterval).map (fun u : unitInterval => lapInv (scale εt i) u)) :=
    fun i => Measure.isProbabilityMeasure_map (hm i).aemeasurable
  have e : noise εt n = (fun (x : Fin n → unitInterval) (i : Fin n) => lapInv (scale εt i) (x i)) ∘
      (fun ω (i : Fin n) => ω i) := rfl
  have hg : Measurable (fun (x : Fin n → unitInterval) (i : Fin n) => lapInv (scale εt i) (x i)) :=
    measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i)
  have hf : Measurable (fun (ω : ℕ → unitInterval) (i : Fin n) => ω i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [e, ← Measure.map_map hg hf, hr, Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  exact map_lapInv _ (scale_pos εt h _)

/-! ### The events -/

/-! ### The SVT state -/

/-! ### The execution -/

section Exec

variable {Z : Type} (τ εt : ℝ) (A : Adversary Unit unitInterval Bool Z)

end Exec

/-! ### Assembly -/

end NodeStableProj.Dev.SVT
end

section
open MeasureTheory
open NodeStableProj.Main PrivLearn.Generic

namespace NodeStableProj.Dev.C38P

/-! ### The detector run by a mechanism -/

noncomputable def nz (εt : ℝ) (tp : ℕ → unitInterval) : ℕ → ℝ :=
  fun l => lapInv (NodeStableProj.Dev.SVT.scale εt l) (tp l)

noncomputable def det (τ εt : ℝ) (tp : ℕ → unitInterval) (bs : List unitInterval) : Detector :=
  bs.foldl (fun d (b : unitInterval) => d.increment τ (nz εt tp) (b : ℝ)) Detector.init

lemma det_append (τ εt : ℝ) (tp : ℕ → unitInterval) (bs : List unitInterval) (b : unitInterval) :
    det τ εt tp (bs ++ [b]) = (det τ εt tp bs).increment τ (nz εt tp) (b : ℝ) := by
  simp [det, List.foldl_append]

lemma inc_calls (τ : ℝ) (noise : ℕ → ℝ) (b : ℝ) (d : Detector) :
    (d.increment τ noise b).calls = d.calls + 1 := by
  unfold Detector.increment; split_ifs <;> rfl

lemma inc_congr (τ : ℝ) (n1 n2 : ℕ → ℝ) (b : ℝ) (d : Detector) (h0 : n1 0 = n2 0)
    (h1 : n1 (d.calls + 1) = n2 (d.calls + 1)) :
    d.increment τ n1 b = d.increment τ n2 b := by
  unfold Detector.increment; rw [h0, h1]

lemma svt_eq (τ εt : ℝ) (tp : ℕ → unitInterval) (bs : List unitInterval) :
    svtState τ εt tp bs = ((det τ εt tp bs).count, (det τ εt tp bs).flag) ∧
      (det τ εt tp bs).calls = bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [svtState, det, Detector.init]
  | append_singleton bs b ih =>
    have hstep : svtState τ εt tp (bs ++ [b]) =
        (if (svtState τ εt tp bs).2 then svtState τ εt tp bs
         else ((svtState τ εt tp bs).1 + (b : ℝ),
           decide (τ + lapInv (2 / εt) (tp 0) <
             (svtState τ εt tp bs).1 + (b : ℝ) + lapInv (4 / εt) (tp (1 + bs.length))))) := by
      unfold svtState
      rw [List.zipIdx_append, List.foldl_append]
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, by rw [det_append, inc_calls, ih.2]; simp⟩
    rw [hstep, det_append, ih.1]
    unfold Detector.increment
    by_cases hf : (det τ εt tp bs).flag = true
    · simp [hf]
    · have e0 : nz εt tp 0 = lapInv (2 / εt) (tp 0) := rfl
      have e1 : nz εt tp (bs.length + 1) = lapInv (4 / εt) (tp (bs.length + 1)) := rfl
      simp only [if_neg hf, ih.2, e0, e1, Nat.add_comm 1]

/-! ### Measurability of the projection in the noise -/

structure Meas {α : Type} [MeasurableSpace α] (S : α → Alg1State) : Prop where
  count : ∀ u, Measurable (fun x => ((S x).det u).count)
  flag : ∀ u, MeasurableSet {x | ((S x).det u).flag = true}
  calls : ∀ u, ∃ c, ∀ x, ((S x).det u).calls = c
  H : ∀ e, MeasurableSet {x | e ∈ (S x).H}

lemma meas_inc {α : Type} [MeasurableSpace α] (τ : ℝ) (d : α → Detector) (noise : α → ℕ → ℝ)
    (a : α → ℝ) (hc : Measurable (fun x => (d x).count))
    (hf : MeasurableSet {x | (d x).flag = true}) (hk : ∃ c, ∀ x, (d x).calls = c)
    (hn : ∀ l, Measurable (fun x => noise x l)) (ha : Measurable a) :
    Measurable (fun x => ((d x).increment τ (noise x) (a x)).count) ∧
    MeasurableSet {x | ((d x).increment τ (noise x) (a x)).flag = true} ∧
    ∃ c, ∀ x, ((d x).increment τ (noise x) (a x)).calls = c := by
  classical
  obtain ⟨c, hk⟩ := hk
  refine ⟨?_, ?_, c + 1, fun x => by rw [inc_calls, hk]⟩
  · simp only [NodeStableProj.Dev.Proj.inc_count]
    exact Measurable.ite hf hc (hc.add ha)
  · have e : {x | ((d x).increment τ (noise x) (a x)).flag = true} =
        {x | (d x).flag = true} ∪ {x | τ + noise x 0 < (d x).count + a x + noise x (c + 1)} := by
      ext x
      unfold Detector.increment
      by_cases h : (d x).flag = true <;> simp [h, hk]
    rw [e]
    exact hf.union (measurableSet_lt ((hn 0).const_add τ) ((hc.add ha).add (hn _)))

lemma meas_step {α : Type} [MeasurableSpace α] (D Dhat : ℕ) (G : Graph) (ν : α → ℕ → ℕ → ℝ)
    (hν : ∀ u l, Measurable (fun x => ν x u l)) (S : α → Alg1State) (hS : Meas S) (p : ℕ × ℕ) :
    Meas (fun x => alg1Step D Dhat G (ν x) (S x) p) := by
  classical
  obtain ⟨u, v⟩ := p
  have hadd : MeasurableSet {x | NodeStableProj.Dev.Proj.addB G (S x) u v = true} := by
    have e : {x | NodeStableProj.Dev.Proj.addB G (S x) u v = true} =
        {_x : α | s(u, v) ∈ G.E} ∩ {x | ((S x).det u).flag = true}ᶜ ∩
          {x | ((S x).det v).flag = true}ᶜ := by
      ext x
      simp [NodeStableProj.Dev.Proj.addB, and_assoc]
    rw [e]
    exact ((MeasurableSet.const _).inter (hS.flag u).compl).inter (hS.flag v).compl
  have ha : Measurable (fun x => if NodeStableProj.Dev.Proj.addB G (S x) u v = true
      then (1:ℝ) else 0) := Measurable.ite hadd measurable_const measurable_const
  have hu := meas_inc (((D : ℝ) + Dhat) / 2) (fun x => (S x).det u) (fun x => ν x u) _
    (hS.count u) (hS.flag u) (hS.calls u) (hν u) ha
  have hv := meas_inc (((D : ℝ) + Dhat) / 2) (fun x => (S x).det v) (fun x => ν x v) _
    (hS.count v) (hS.flag v) (hS.calls v) (hν v) ha
  have hdet : ∀ w, Measurable (fun x => ((alg1Step D Dhat G (ν x) (S x) (u, v)).det w).count) ∧
      MeasurableSet {x | ((alg1Step D Dhat G (ν x) (S x) (u, v)).det w).flag = true} ∧
      ∃ c, ∀ x, ((alg1Step D Dhat G (ν x) (S x) (u, v)).det w).calls = c := by
    intro w
    by_cases hwv : w = v
    · subst hwv
      simp only [NodeStableProj.Dev.Proj.step_det_b]
      exact hv
    · by_cases hwu : w = u
      · subst hwu
        simp only [NodeStableProj.Dev.Proj.step_det_a D Dhat G _ _ w v hwv]
        exact hu
      · simp only [NodeStableProj.Dev.Proj.step_det_other D Dhat G _ _ u v w hwu hwv]
        exact ⟨hS.count w, hS.flag w, hS.calls w⟩
  refine ⟨fun w => (hdet w).1, fun w => (hdet w).2.1, fun w => (hdet w).2.2, fun e => ?_⟩
  have e' : {x | e ∈ (alg1Step D Dhat G (ν x) (S x) (u, v)).H} =
      {x | e ∈ (S x).H} ∪ ({x | NodeStableProj.Dev.Proj.addB G (S x) u v = true} ∩
        {_x | e = s(u, v)}) := by
    ext x
    simp only [NodeStableProj.Dev.Proj.step_H, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]
    by_cases h : NodeStableProj.Dev.Proj.addB G (S x) u v = true
    · simp [h, or_comm]
    · simp [h]
  rw [e']
  exact (hS.H e).union (hadd.inter (MeasurableSet.const _))

lemma meas_fold {α : Type} [MeasurableSpace α] (D Dhat : ℕ) (G : Graph) (ν : α → ℕ → ℕ → ℝ)
    (hν : ∀ u l, Measurable (fun x => ν x u l)) (l : List (ℕ × ℕ)) :
    ∀ (S : α → Alg1State), Meas S → Meas (fun x => l.foldl (alg1Step D Dhat G (ν x)) (S x)) := by
  induction l with
  | nil => intro S hS; exact hS
  | cons p ps ih =>
    intro S hS
    exact ih _ (meas_step D Dhat G ν hν S hS p)

lemma meas_proj {α : Type} [MeasurableSpace α] (D Dhat : ℕ) (G : Graph) (ν : α → ℕ → ℕ → ℝ)
    (hν : ∀ u l, Measurable (fun x => ν x u l)) (v : ℕ) :
    Measurable (fun x => (projTilde D Dhat G (ν x)).deleteVertex v) := by
  classical
  have hS : Meas (fun x => alg1Final D Dhat G (ν x)) := by
    refine meas_fold D Dhat G ν hν _ (fun _ => Alg1State.init) ⟨?_, ?_, ?_, ?_⟩
    · intro u; exact measurable_const
    · intro u; exact MeasurableSet.const _
    · intro u; exact ⟨0, fun _ => rfl⟩
    · intro e; exact MeasurableSet.const _
  set K : α → Finset (Sym2 ℕ) := fun x => (alg1Final D Dhat G (ν x)).H.filter (· ∈ G.E) with hK
  have hKm : ∀ T : Finset (Sym2 ℕ), MeasurableSet {x | K x = T} := by
    intro T
    by_cases hT : T ⊆ G.E
    · have e : {x | K x = T} = ⋂ e ∈ G.E, {x | e ∈ (alg1Final D Dhat G (ν x)).H ↔ e ∈ T} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter, hK]
        constructor
        · intro h e he
          rw [← h]; simp [he]
        · intro h
          ext e
          rw [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact (h e h2).1 h1
          · intro he; exact ⟨(h e (hT he)).2 he, hT he⟩
      rw [e]
      refine Finset.measurableSet_biInter _ (fun e _ => ?_)
      by_cases he : e ∈ T
      · simpa [he] using hS.H e
      · have : {x | e ∈ (alg1Final D Dhat G (ν x)).H ↔ e ∈ T} =
            {x | e ∈ (alg1Final D Dhat G (ν x)).H}ᶜ := by
          ext x; simp [he]
        rw [this]; exact (hS.H e).compl
    · have : {x | K x = T} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        apply hT
        intro e he
        rw [← h] at he
        exact (Finset.mem_filter.1 he).2
      rw [this]; exact MeasurableSet.empty
  intro O _
  let g : Finset (Sym2 ℕ) → Graph := fun T => (G.withEdges T).deleteVertex v
  have hg : ∀ x, (projTilde D Dhat G (ν x)).deleteVertex v = g (K x) := by
    intro x
    have : projTilde D Dhat G (ν x) = G.withEdges (K x) := by
      unfold projTilde
      ext1
      · rfl
      · simp [Graph.withEdges, hK, Finset.filter_filter]
    rw [this]
  have e : (fun x => (projTilde D Dhat G (ν x)).deleteVertex v) ⁻¹' O =
      ⋃ T ∈ G.E.powerset.filter (fun T => g T ∈ O), {x | K x = T} := by
    ext x
    simp only [Set.mem_preimage, hg, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop,
      Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      refine ⟨K x, ⟨fun e he => (Finset.mem_filter.1 he).2, h⟩, rfl⟩
    · rintro ⟨T, ⟨_, h⟩, rfl⟩; exact h
  rw [e]
  exact Finset.measurableSet_biUnion _ (fun T _ => hKm T)

/-! ### The noise law -/

noncomputable def psi {V : Finset ℕ} {v : ℕ} (x : ↥(V.erase v) → Fin V.card → ℝ) :
    ↥V → Fin V.card → ℝ :=
  fun u j => if h : (u : ℕ) ∈ V.erase v then x ⟨u, h⟩ j else 0

noncomputable def nu {V : Finset ℕ} (v : ℕ) (ω : ℕ → ℝ) (x : ↥(V.erase v) → Fin V.card → ℝ) :
    ℕ → ℕ → ℝ :=
  Function.update (extendNoise (psi x)) v ω

noncomputable def F (D Dhat : ℕ) (V : Finset ℕ) (K : Graph) (v : ℕ) (ω : ℕ → ℝ)
    (x : ↥(V.erase v) → Fin V.card → ℝ) : Graph :=
  (projTilde D Dhat K (nu v ω x)).deleteVertex v

lemma measurable_nu {V : Finset ℕ} (v : ℕ) (ω : ℕ → ℝ) (u l : ℕ) :
    Measurable (fun x : ↥(V.erase v) → Fin V.card → ℝ => nu v ω x u l) := by
  unfold nu
  by_cases h : u = v
  · subst h
    simp only [Function.update_self]
    exact measurable_const
  · simp only [Function.update_of_ne h]
    unfold extendNoise psi
    by_cases h1 : u ∈ V
    · by_cases h2 : l < V.card
      · simp only [dif_pos h1, dif_pos h2]
        have h3 : u ∈ V.erase v := Finset.mem_erase.2 ⟨h, h1⟩
        simp only [dif_pos h3]
        exact (measurable_pi_apply _).comp (measurable_pi_apply _)
      · simp only [dif_pos h1, dif_neg h2]
        exact measurable_const
    · simp only [dif_neg h1]
      exact measurable_const

lemma measurable_F (D Dhat : ℕ) (V : Finset ℕ) (K : Graph) (v : ℕ) (ω : ℕ → ℝ) :
    Measurable (F D Dhat V K v ω) :=
  meas_proj D Dhat K _ (measurable_nu v ω) v

lemma pi_restrict {ι κ : Type} [Fintype ι] [Fintype κ] {X : Type} [MeasurableSpace X]
    (f : κ → ι) (hf : Function.Injective f) (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (fun x k => x (f k)) = Measure.pi (fun k => μ (f k)) := by
  classical
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  have hm : Measurable (fun (x : ι → X) k => x (f k)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ι → Set X := fun i => ⋂ k, ⋂ (_ : f k = i), s k
  have ht : ∀ k, t (f k) = s k := by
    intro k
    ext y
    simp only [t, Set.mem_iInter]
    constructor
    · intro h; exact h k rfl
    · intro h k' e; rw [hf e]; exact h
  have e : (fun (x : ι → X) k => x (f k)) ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      simp only [t, Set.mem_iInter]
      intro k hk
      subst hk; exact h k
    · intro h k
      rw [← ht k]; exact h _
  rw [e, Measure.pi_pi]
  have h1 : ∏ i, μ i (t i) = ∏ i ∈ Finset.univ.image f, μ i (t i) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    have : t i = Set.univ := by
      refine Set.eq_univ_of_forall (fun y => ?_)
      simp only [t, Set.mem_iInter]
      intro k hk
      exact absurd (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩) hi
    rw [this, measure_univ]
  rw [h1, Finset.prod_image (fun a _ b _ h => hf h)]
  exact Finset.prod_congr rfl (fun k _ => by rw [ht])

noncomputable def rowLaw (εt : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun j : Fin n => laplace (NodeStableProj.Dev.SVT.scale εt j))

lemma law_noise (D Dhat : ℕ) (εt : ℝ) (hεt : 0 < εt) (V : Finset ℕ) (K : Graph) (v : ℕ)
    (ω : ℕ → ℝ) :
    (noiseLaw εt V).map (fun ν => (projTilde D Dhat K (Function.update (extendNoise ν) v ω)).deleteVertex v)
      = (Measure.pi fun _ : ↥(V.erase v) => rowLaw εt V.card).map (F D Dhat V K v ω) := by
  have hp : ∀ j : ℕ, IsProbabilityMeasure (laplace (NodeStableProj.Dev.SVT.scale εt j)) :=
    fun j => NodeStableProj.Dev.Lap.lap_prob _ (NodeStableProj.Dev.SVT.scale_pos εt hεt _)
  have : IsProbabilityMeasure (rowLaw εt V.card) := by
    unfold rowLaw; infer_instance
  let f : ↥(V.erase v) → ↥V := fun k => ⟨k.1, Finset.mem_of_mem_erase k.2⟩
  have hf : Function.Injective f := fun a b h => by
    apply Subtype.ext
    exact congrArg (fun z : ↥V => z.1) h
  have hR : Measurable (fun (ν : ↥V → Fin V.card → ℝ) k => ν (f k)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply _
  have e : (fun ν : ↥V → Fin V.card → ℝ =>
        (projTilde D Dhat K (Function.update (extendNoise ν) v ω)).deleteVertex v)
      = F D Dhat V K v ω ∘ (fun ν k => ν (f k)) := by
    funext ν
    have : Function.update (extendNoise ν) v ω = nu v ω (fun k => ν (f k)) := by
      unfold nu
      funext u
      by_cases h : u = v
      · subst h; simp
      · simp only [Function.update_of_ne h]
        funext l
        unfold extendNoise psi
        by_cases h1 : u ∈ V
        · have h3 : u ∈ V.erase v := Finset.mem_erase.2 ⟨h, h1⟩
          simp only [dif_pos h1, dif_pos h3]
          rfl
        · simp only [dif_neg h1]
    simp only [Function.comp_apply, F, this]
  have hn : noiseLaw εt V = Measure.pi (fun _ : ↥V => rowLaw εt V.card) := rfl
  rw [e, ← Measure.map_map (measurable_F _ _ _ _ _ _) hR, hn,
    pi_restrict f hf (fun _ => rowLaw εt V.card)]

noncomputable def N (εt : ℝ) (n : ℕ) {J : Type} (ωM : J → ℕ → unitInterval) : J → Fin n → ℝ :=
  fun j => NodeStableProj.Dev.SVT.noise εt n (ωM j)

lemma measurable_N (εt : ℝ) (n : ℕ) {J : Type} : Measurable (N εt n (J := J)) :=
  measurable_pi_lambda _ fun _ =>
    (NodeStableProj.Dev.SVT.measurable_noise _ _).comp (measurable_pi_apply _)

lemma law_tape (εt : ℝ) (hεt : 0 < εt) (n : ℕ) {J : Type} [Fintype J] :
    (tapeLaw.prod (Measure.infinitePi fun _ : J => tapeLaw)).map (fun w => N εt n w.2)
      = Measure.pi fun _ : J => rowLaw εt n := by
  have : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance
  have e : (fun w : (ℕ → unitInterval) × (J → ℕ → unitInterval) => N εt n w.2)
      = N εt n ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map (measurable_N _ _) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.infinitePi_eq_pi]
  have hm : Measurable (NodeStableProj.Dev.SVT.noise εt n) :=
    NodeStableProj.Dev.SVT.measurable_noise _ _
  have : IsProbabilityMeasure (tapeLaw.map (NodeStableProj.Dev.SVT.noise εt n)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have h := Measure.pi_map_pi (μ := fun _ : J => tapeLaw)
    (f := fun _ : J => NodeStableProj.Dev.SVT.noise εt n) (fun _ => hm.aemeasurable)
  refine h.trans ?_
  rw [NodeStableProj.Dev.SVT.map_noise εt hεt n]
  rfl

/-! ### The adversary -/

structure Sim where
  flag : ℕ → Bool
  dv : Detector
  H : Finset (Sym2 ℕ)

noncomputable def sim0 : Sim := ⟨fun _ => false, Detector.init, ∅⟩

structure Ctx where
  τ : ℝ
  v : ℕ
  ω : ℕ → ℝ
  G : Graph
  G' : Graph

variable (c : Ctx)

def inv (p : ℕ × ℕ) : Prop := p.1 = c.v ∨ p.2 = c.v

instance (p : ℕ × ℕ) : Decidable (inv c p) := by unfold inv; infer_instance

def oth (p : ℕ × ℕ) : ℕ := if p.1 = c.v then p.2 else p.1

def vA (st : Sim) (p : ℕ × ℕ) : Bool :=
  decide (s(p.1, p.2) ∈ c.G'.E) && !st.flag (oth c p) && !st.dv.flag

def nA (st : Sim) (p : ℕ × ℕ) : Bool :=
  decide (s(p.1, p.2) ∈ c.G.E) && !st.flag p.1 && !st.flag p.2

def tg (p : ℕ × ℕ) : List ℕ := if inv c p then [oth c p] else [p.1, p.2]

def msg (st : Sim) (p : ℕ × ℕ) : Bool × Bool :=
  if inv c p then (false, vA c st p) else (nA c st p, nA c st p)

def bit (a : Bool) : unitInterval := if a then 1 else 0

lemma bit_val (a : Bool) : (bit a : ℝ) = if a then 1 else 0 := by cases a <;> simp [bit]

lemma bit_ne {a a' : Bool} (h : bit a ≠ bit a') : a ≠ a' := fun e => h (by rw [e])

noncomputable def adv (st : Sim) (p : ℕ × ℕ) (ys : List Bool) : Sim :=
  if inv c p then
    { flag := Function.update st.flag (oth c p) (ys.getD 0 false)
      dv := st.dv.increment c.τ c.ω (if vA c st p then 1 else 0)
      H := st.H }
  else
    { flag := Function.update (Function.update st.flag p.1 (ys.getD 0 false)) p.2 (ys.getD 1 false)
      dv := st.dv
      H := if nA c st p then insert s(p.1, p.2) st.H else st.H }

noncomputable def run {J : Type} (toJ : ℕ → J) :
    List (ℕ × ℕ) → List Bool → Sim → unitInterval × unitInterval × J
  | [], _, _ => (0, 0, toJ 0)
  | p :: ps, ys, st =>
    if ys.length < (tg c p).length then
      (bit (msg c st p).1, bit (msg c st p).2, toJ ((tg c p).getD ys.length 0))
    else run toJ ps (ys.drop (tg c p).length) (adv c st p (ys.take (tg c p).length))

noncomputable def fin : List (ℕ × ℕ) → List Bool → Sim → Sim
  | [], _, st => st
  | p :: ps, ys, st => fin ps (ys.drop (tg c p).length) (adv c st p (ys.take (tg c p).length))

def nc (l : List (ℕ × ℕ)) : ℕ := (l.flatMap (tg c)).length

lemma nc_cons (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : nc c (p :: l) = (tg c p).length + nc c l := by
  simp [nc]

lemma nc_snoc (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : nc c (l ++ [p]) = nc c l + (tg c p).length := by
  simp [nc]

lemma run_append {J : Type} (toJ : ℕ → J) (pre suf : List (ℕ × ℕ)) :
    ∀ (ys zs : List Bool) (st : Sim), ys.length = nc c pre →
      run c toJ (pre ++ suf) (ys ++ zs) st = run c toJ suf zs (fin c pre ys st) := by
  induction pre with
  | nil =>
    intro ys zs st h
    have : ys = [] := List.length_eq_zero_iff.1 (by simpa [nc] using h)
    subst this; rfl
  | cons p ps ih =>
    intro ys zs st h
    rw [nc_cons] at h
    have hle : (tg c p).length ≤ ys.length := by omega
    have h1 : ¬ (ys ++ zs).length < (tg c p).length := by
      rw [List.length_append]; omega
    rw [List.cons_append, run, if_neg h1, List.drop_append_of_le_length hle,
      List.take_append_of_le_length hle, fin]
    exact ih _ _ _ (by rw [List.length_drop]; omega)

lemma fin_snoc (pre : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    ∀ (ys zs : List Bool) (st : Sim), ys.length = nc c pre → zs.length = (tg c p).length →
      fin c (pre ++ [p]) (ys ++ zs) st = adv c (fin c pre ys st) p zs := by
  induction pre with
  | nil =>
    intro ys zs st h hz
    have : ys = [] := List.length_eq_zero_iff.1 (by simpa [nc] using h)
    subst this
    simp only [List.nil_append, fin]
    rw [List.take_of_length_le hz.le]
  | cons q qs ih =>
    intro ys zs st h hz
    rw [nc_cons] at h
    have hle : (tg c q).length ≤ ys.length := by omega
    rw [List.cons_append, fin, List.drop_append_of_le_length hle,
      List.take_append_of_le_length hle]
    conv_rhs => rw [fin]
    exact ih _ _ _ (by rw [List.length_drop]; omega) hz

/-! ### The execution -/

section Exec
variable {J : Type} [DecidableEq J] {Z : Type} (τ εt : ℝ)

def ins (b : Bool) (h : List (Step J unitInterval Bool)) (j : J) : List unitInterval :=
  (h.filter fun r => decide (r.2.2.1 = j)).map (fun r => if b then r.2.1 else r.1)

lemma ins_snoc (b : Bool) (h : List (Step J unitInterval Bool)) (r : Step J unitInterval Bool)
    (j : J) : ins b (h ++ [r]) j = ins b h j ++ (if r.2.2.1 = j then [if b then r.2.1 else r.1] else []) := by
  unfold ins
  rw [List.filter_append, List.map_append]
  by_cases e : r.2.2.1 = j <;> simp [e]

lemma exec_succ (A : Adversary J unitInterval Bool Z) (b : Bool) (ωA : ℕ → unitInterval)
    (ωM : J → ℕ → unitInterval) (t : ℕ) (h : List (Step J unitInterval Bool))
    (hh : execution (fun _ => svtMechanism τ εt) A b ωA ωM t = h)
    (m0 m1 : unitInterval) (j : J) (hq : A.query ωA (h.map fun r => r.2.2.2) = (m0, m1, j)) :
    execution (fun _ => svtMechanism τ εt) A b ωA ωM (t + 1) =
      h ++ [(m0, m1, j, (det τ εt (ωM j) (ins b h j ++ [if b then m1 else m0])).flag)] := by
  simp only [execution, hh, hq]
  have : (svtMechanism τ εt).resp (ωM j) (ins b h j ++ [if b then m1 else m0])
      = (det τ εt (ωM j) (ins b h j ++ [if b then m1 else m0])).flag := by
    change (svtState _ _ _ _).2 = _
    rw [(svt_eq _ _ _ _).1]
  rw [← this]
  rfl

end Exec

/-! ### Counting pairs -/

def cnt (l : List (ℕ × ℕ)) (u : ℕ) : ℕ := (l.filter fun p => decide (u = p.1 ∨ u = p.2)).length

lemma cnt_snoc (l : List (ℕ × ℕ)) (p : ℕ × ℕ) (u : ℕ) :
    cnt (l ++ [p]) u = cnt l u + if u = p.1 ∨ u = p.2 then 1 else 0 := by
  unfold cnt
  rw [List.filter_append, List.length_append]
  by_cases h : u = p.1 ∨ u = p.2 <;> simp [h]

lemma lexPairs_V (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) : p.1 ∈ V ∧ p.2 ∈ V := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := hp
  exact ⟨hu, hv⟩

lemma cnt_le (V : Finset ℕ) (u : ℕ) (hu : u ∈ V) : cnt (lexPairs V) u ≤ V.card - 1 := by
  unfold cnt
  set l := (lexPairs V).filter fun p => decide (u = p.1 ∨ u = p.2) with hl
  have hnd : l.Nodup := (NodeStableProj.Dev.Proj.lexPairs_nodup V).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_erase_of_mem hu]
  have hmem : ∀ p ∈ l.toFinset, (p.1 ∈ V ∧ p.2 ∈ V) ∧ p.1 < p.2 ∧ (u = p.1 ∨ u = p.2) := by
    intro p hp
    rw [List.mem_toFinset, hl, List.mem_filter, decide_eq_true_eq] at hp
    exact ⟨lexPairs_V V p hp.1, NodeStableProj.Dev.Proj.lexPairs_lt V p hp.1, hp.2⟩
  refine Finset.card_le_card_of_injOn (fun p => if p.1 = u then p.2 else p.1) ?_ ?_
  · intro p hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem p hp
    rw [Finset.mem_coe, Finset.mem_erase]
    dsimp only
    split_ifs with h
    · exact ⟨by omega, h2⟩
    · exact ⟨h, h1⟩
  · intro p hp q hq e
    obtain ⟨_, h3, h4⟩ := hmem p hp
    obtain ⟨_, h3', h4'⟩ := hmem q hq
    dsimp only at e
    apply Prod.ext <;> split_ifs at e <;> omega

/-! ### The invariant -/

section Main
variable (D Dhat : ℕ) (εt : ℝ) (V : Finset ℕ) (G G' : Graph) (vstar : ℕ) (ω : ℕ → ℝ)

noncomputable def ctx : Ctx := ⟨((D : ℝ) + Dhat) / 2, vstar, ω, G, G'⟩

noncomputable def toJ (hne : (V.erase vstar).Nonempty) (u : ℕ) : ↥(V.erase vstar) :=
  if h : u ∈ V.erase vstar then ⟨u, h⟩ else ⟨hne.choose, hne.choose_spec⟩

noncomputable def A (hne : (V.erase vstar).Nonempty) :
    Adversary ↥(V.erase vstar) unitInterval Bool Graph where
  T := nc (ctx D Dhat G G' vstar ω) (lexPairs V)
  query := fun _ ys => run (ctx D Dhat G G' vstar ω) (toJ V vstar hne) (lexPairs V) ys sim0
  out := fun _ ys => (G.deleteVertex vstar).withEdges
    (fin (ctx D Dhat G G' vstar ω) (lexPairs V) ys sim0).H

def diff (r : Step ↥(V.erase vstar) unitInterval Bool) : Prop := r.1 ≠ r.2.1

structure Inv (b : Bool) (K : Graph) (ωM : ↥(V.erase vstar) → ℕ → unitInterval)
    (hne : (V.erase vstar).Nonempty) (ν : ℕ → ℕ → ℝ) (pre : List (ℕ × ℕ))
    (h : List (Step ↥(V.erase vstar) unitInterval Bool)) (st : Sim) (S : Alg1State) : Prop where
  len : h.length = nc (ctx D Dhat G G' vstar ω) pre
  flag : ∀ u ∈ V.erase vstar, st.flag u = (S.det u).flag
  dets : ∀ u ∈ V.erase vstar,
    S.det u = det (((D : ℝ) + Dhat) / 2) εt (ωM (toJ V vstar hne u)) (ins b h (toJ V vstar hne u))
  calls : ∀ u, (S.det u).calls = cnt pre u
  edges : st.H = S.H.filter (fun e => vstar ∉ e)
  dv : b = true → st.dv = S.det vstar
  dvcalls : st.dv.calls = cnt pre vstar
  dvnat : ∃ n : ℕ, st.dv.count = n
  dvle : st.dv.count ≤ Dhat
  dvlt : st.dv.flag = false → st.dv.count < Dhat
  total : ∀ [DecidablePred (diff V vstar)],
    ((h.filter fun r => decide (diff V vstar r)).length : ℝ) ≤ st.dv.count
  each : ∀ (j : ↥(V.erase vstar)) [DecidablePred (fun r => diff V vstar r ∧ r.2.2.1 = j)],
    (h.filter fun r => decide (diff V vstar r ∧ r.2.2.1 = j)).length ≤
      (pre.filter fun p => decide (inv (ctx D Dhat G G' vstar ω) p ∧
        oth (ctx D Dhat G G' vstar ω) p = j.1)).length

end Main

lemma toJ_val (V : Finset ℕ) (vstar : ℕ) (hne : (V.erase vstar).Nonempty) (u : ℕ)
    (hu : u ∈ V.erase vstar) : toJ V vstar hne u = ⟨u, hu⟩ := dif_pos hu

lemma toJ_inj (V : Finset ℕ) (vstar : ℕ) (hne : (V.erase vstar).Nonempty) (u w : ℕ)
    (hu : u ∈ V.erase vstar) (hw : w ∈ V.erase vstar) (h : toJ V vstar hne u = toJ V vstar hne w) :
    u = w := by
  rw [toJ_val V vstar hne u hu, toJ_val V vstar hne w hw] at h
  exact congrArg Subtype.val h

open Classical in
lemma filter_snoc_len {α : Type} (l : List α) (a : α) (p : α → Bool) :
    ((l ++ [a]).filter p).length = (l.filter p).length + if p a = true then 1 else 0 := by
  rw [List.filter_append, List.length_append]
  by_cases h : p a = true <;> simp [h]

lemma dv_step (D Dhat : ℕ) (hDD : D < Dhat) (ω : ℕ → ℝ) (n : ℕ)
    (hω : Good (((Dhat : ℝ) - D) / 2) n ω) (d : Detector) (a : Bool)
    (ha : a = true → d.flag = false) (hc : d.calls + 1 ≤ n - 1)
    (hnat : ∃ m : ℕ, d.count = m) (hle : d.count ≤ Dhat) (hlt : d.flag = false → d.count < Dhat) :
    let d' := d.increment (((D : ℝ) + Dhat) / 2) ω (if a then 1 else 0)
    (∃ m : ℕ, d'.count = m) ∧ d'.count ≤ Dhat ∧ (d'.flag = false → d'.count < Dhat) ∧
      d.count + (if a then 1 else 0) = d'.count := by
  intro d'
  by_cases hf : d.flag = true
  · have haf : a = false := by
      cases a
      · rfl
      · rw [ha rfl] at hf; exact absurd hf (by decide)
    have e : d'.count = d.count := by
      simp [d', NodeStableProj.Dev.Proj.inc_count, hf]
    have e' : d'.flag = true := NodeStableProj.Dev.Proj.inc_flag_true _ _ _ _ hf
    refine ⟨by rw [e]; exact hnat, by rw [e]; exact hle, fun h => ?_, by simp [e, haf]⟩
    rw [e'] at h; exact absurd h (by decide)
  · have hf' : d.flag = false := by simpa using hf
    have e : d'.count = d.count + (if a then 1 else 0) := by
      simp [d', NodeStableProj.Dev.Proj.inc_count, hf']
    obtain ⟨m, hm⟩ := hnat
    have hmlt : m < Dhat := by
      have := hlt hf'
      rw [hm] at this
      exact_mod_cast this
    have hm1 : ((m : ℝ) + 1) ≤ Dhat := by exact_mod_cast hmlt
    refine ⟨?_, ?_, ?_, e.symm⟩
    · refine ⟨m + (if a then 1 else 0), ?_⟩
      rw [e, hm]; cases a <;> simp
    · rw [e, hm]; cases a
      · simpa using (by linarith : (m : ℝ) ≤ Dhat)
      · simpa using hm1
    · intro hfl
      have h2 : d'.flag = decide (((D : ℝ) + Dhat) / 2 + ω 0 <
          d.count + (if a then 1 else 0) + ω (d.calls + 1)) := by
        simp [d', Detector.increment, hf']
      rw [h2, decide_eq_false_iff_not, not_lt] at hfl
      have b1 := abs_lt.1 hω.1
      have b2 := abs_lt.1 (hω.2 (d.calls + 1) (by omega) hc)
      rw [e]
      linarith [b1.2, b2.1]

section Step
variable (D Dhat : ℕ) (εt : ℝ) (V : Finset ℕ) (G G' : Graph) (vstar : ℕ) (ω : ℕ → ℝ)

lemma inv_step (hDD : D < Dhat) (hω : Good (((Dhat : ℝ) - D) / 2) V.card ω)
    (hne : (V.erase vstar).Nonempty) (hv : vstar ∈ V) (b : Bool) (K : Graph)
    (hKn : ∀ u w : ℕ, u ≠ vstar → w ≠ vstar → (s(u, w) ∈ K.E ↔ s(u, w) ∈ G.E))
    (hKv : ∀ u w : ℕ, (u = vstar ∨ w = vstar) →
      (s(u, w) ∈ K.E ↔ b = true ∧ s(u, w) ∈ G'.E))
    (ωA : ℕ → unitInterval) (ωM : ↥(V.erase vstar) → ℕ → unitInterval) (ν : ℕ → ℕ → ℝ)
    (hνv : ν vstar = ω)
    (hν : ∀ u (hu : u ∈ V.erase vstar), ∀ l < V.card,
      ν u l = nz εt (ωM (toJ V vstar hne u)) l)
    (pre : List (ℕ × ℕ)) (p : ℕ × ℕ) (suf : List (ℕ × ℕ))
    (hL : lexPairs V = pre ++ p :: suf)
    (hI : Inv D Dhat εt V G G' vstar ω b K ωM hne ν pre
      (execution (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt)
        (A D Dhat V G G' vstar ω hne) b ωA ωM (nc (ctx D Dhat G G' vstar ω) pre))
      (fin (ctx D Dhat G G' vstar ω) pre
        ((execution (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt)
          (A D Dhat V G G' vstar ω hne) b ωA ωM (nc (ctx D Dhat G G' vstar ω) pre)).map
            fun r => r.2.2.2) sim0)
      (pre.foldl (alg1Step D Dhat K ν) Alg1State.init)) :
    Inv D Dhat εt V G G' vstar ω b K ωM hne ν (pre ++ [p])
      (execution (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt)
        (A D Dhat V G G' vstar ω hne) b ωA ωM (nc (ctx D Dhat G G' vstar ω) (pre ++ [p])))
      (fin (ctx D Dhat G G' vstar ω) (pre ++ [p])
        ((execution (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt)
          (A D Dhat V G G' vstar ω hne) b ωA ωM (nc (ctx D Dhat G G' vstar ω) (pre ++ [p]))).map
            fun r => r.2.2.2) sim0)
      ((pre ++ [p]).foldl (alg1Step D Dhat K ν) Alg1State.init) := by
  classical
  set c := ctx D Dhat G G' vstar ω with hc
  set τ : ℝ := ((D : ℝ) + Dhat) / 2 with hτ
  set h := execution (fun _ => svtMechanism τ εt) (A D Dhat V G G' vstar ω hne) b ωA ωM (nc c pre)
    with hh
  set ys := h.map (fun r => r.2.2.2) with hys
  set st := fin c pre ys sim0 with hst
  set S := pre.foldl (alg1Step D Dhat K ν) Alg1State.init with hS
  have hfold : (pre ++ [p]).foldl (alg1Step D Dhat K ν) Alg1State.init
      = alg1Step D Dhat K ν S (p.1, p.2) := by
    rw [List.foldl_append]; rfl
  have hpL : p ∈ lexPairs V := by rw [hL]; simp
  have hlt : p.1 < p.2 := NodeStableProj.Dev.Proj.lexPairs_lt V p hpL
  have hne12 : p.1 ≠ p.2 := hlt.ne
  have hpV := lexPairs_V V p hpL
  have hylen : ys.length = nc c pre := by rw [hys, List.length_map, hI.len]
  have hcnt : ∀ u ∈ V, (u = p.1 ∨ u = p.2) → cnt pre u + 1 ≤ V.card - 1 := by
    intro u hu hup
    refine le_trans ?_ (cnt_le V u hu)
    have e : lexPairs V = (pre ++ [p]) ++ suf := by rw [hL]; simp
    have : cnt (lexPairs V) u = cnt (pre ++ [p]) u + cnt suf u := by
      rw [e]; unfold cnt; rw [List.filter_append, List.length_append]
    rw [this, cnt_snoc, if_pos hup]
    omega
  -- the increment of a real detector in Algorithm 1
  have hincr : ∀ u ∈ V.erase vstar, (u = p.1 ∨ u = p.2) → ∀ a : Bool,
      (S.det u).increment τ (ν u) (if a then 1 else 0) =
        det τ εt (ωM (toJ V vstar hne u)) (ins b h (toJ V vstar hne u) ++ [bit a]) := by
    intro u hu hup a
    have hk := hcnt u (Finset.mem_of_mem_erase hu) hup
    have hcard : 0 < V.card := Finset.card_pos.2 ⟨vstar, hv⟩
    rw [det_append, ← hI.dets u hu, bit_val]
    refine inc_congr _ _ _ _ _ (hν u hu 0 hcard) (hν u hu _ ?_)
    rw [hI.calls]; omega
  have hcalls : ∀ u, ((alg1Step D Dhat K ν S (p.1, p.2)).det u).calls = cnt (pre ++ [p]) u := by
    intro u
    rw [cnt_snoc]
    by_cases h2 : u = p.2
    · subst h2
      rw [NodeStableProj.Dev.Proj.step_det_b, inc_calls, hI.calls, if_pos (Or.inr rfl)]
    · by_cases h1 : u = p.1
      · subst h1
        rw [NodeStableProj.Dev.Proj.step_det_a D Dhat K ν S p.1 p.2 hne12, inc_calls, hI.calls,
          if_pos (Or.inl rfl)]
      · rw [NodeStableProj.Dev.Proj.step_det_other D Dhat K ν S p.1 p.2 u h1 h2, hI.calls,
          if_neg (not_or.2 ⟨h1, h2⟩), add_zero]
  have hq0 : (A D Dhat V G G' vstar ω hne).query ωA ys =
      (bit (msg c st p).1, bit (msg c st p).2, toJ V vstar hne ((tg c p).getD 0 0)) := by
    change run c (toJ V vstar hne) (lexPairs V) ys sim0 = _
    have := run_append c (toJ V vstar hne) pre (p :: suf) ys [] sim0 hylen
    rw [List.append_nil, ← hL] at this
    rw [this, run, if_pos]
    · rfl
    · unfold tg; split_ifs <;> simp
  by_cases hinv : inv c p
  · -- a pair through v*
    set u := oth c p with hu
    have htg : tg c p = [u] := if_pos hinv
    have hinv' : p.1 = vstar ∨ p.2 = vstar := hinv
    have hup : (u = p.1 ∨ u = p.2) ∧ (vstar = p.1 ∨ vstar = p.2) ∧ u ≠ vstar ∧
        (∀ w, (w = p.1 ∨ w = p.2) → w = u ∨ w = vstar) := by
      have e : u = if p.1 = vstar then p.2 else p.1 := rfl
      by_cases h1 : p.1 = vstar
      · rw [if_pos h1] at e
        refine ⟨Or.inr e, Or.inl h1.symm, by omega, fun w hw => by omega⟩
      · rw [if_neg h1] at e
        have h2 : p.2 = vstar := hinv'.resolve_left h1
        refine ⟨Or.inl e, Or.inr h2.symm, by omega, fun w hw => by omega⟩
    obtain ⟨hup1, hvp, huv, hcases⟩ := hup
    have huV : u ∈ V := by
      rcases hup1 with e | e <;> rw [e]
      exacts [hpV.1, hpV.2]
    have hue : u ∈ V.erase vstar := Finset.mem_erase.2 ⟨huv, huV⟩
    set j := toJ V vstar hne u with hj
    set a := vA c st p with ha
    have hmsg : msg c st p = (false, a) := if_pos hinv
    set m1 := bit a with hm1
    set x := (if b then m1 else bit false) with hx
    have hxbit : x = bit (b && a) := by
      rw [hx, hm1]; cases b <;> rfl
    set o := (det τ εt (ωM j) (ins b h j ++ [x])).flag with ho
    have hexec : execution (fun _ => svtMechanism τ εt) (A D Dhat V G G' vstar ω hne) b ωA ωM
        (nc c (pre ++ [p])) = h ++ [(bit false, m1, j, o)] := by
      rw [nc_snoc, htg, List.length_singleton]
      refine exec_succ τ εt _ b ωA ωM _ h hh.symm (bit false) m1 j ?_
      rw [← hys, hq0, hmsg, htg]
      rfl
    have houts : (h ++ [(bit false, m1, j, o)]).map (fun r => r.2.2.2) = ys ++ [o] := by
      rw [List.map_append]; rfl
    have hsim : fin c (pre ++ [p]) (ys ++ [o]) sim0 = adv c st p [o] :=
      fin_snoc c pre p ys [o] sim0 hylen (by rw [htg]; rfl)
    have hadv : adv c st p [o] =
        { flag := Function.update st.flag u o
          dv := st.dv.increment τ ω (if a then 1 else 0)
          H := st.H } := if_pos hinv
    -- the value used by Algorithm 1
    have hadd : NodeStableProj.Dev.Proj.addB K S p.1 p.2 = (b && a) := by
      have hK := hKv p.1 p.2 hinv'
      rw [ha]
      unfold NodeStableProj.Dev.Proj.addB vA
      rw [← hu]
      cases hb : b
      · have : s(p.1, p.2) ∉ K.E := fun h' => by
          have := (hK.1 h').1
          rw [hb] at this; exact absurd this (by decide)
        simp [this]
      · have e1 : decide (s(p.1, p.2) ∈ K.E) = decide (s(p.1, p.2) ∈ c.G'.E) := by
          rw [decide_eq_decide, hK, hb]
          exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
        have e2 : st.dv.flag = (S.det vstar).flag := by rw [hI.dv hb]
        have e3 : st.flag u = (S.det u).flag := hI.flag u hue
        rw [e1, Bool.true_and, e2, e3]
        rcases hinv' with h1 | h2
        · have e4 : u = p.2 := by
            rcases hup1 with e | e
            · exact absurd (e.trans h1) huv
            · exact e
          rw [e4, h1]
          cases (S.det vstar).flag <;> cases (S.det p.2).flag <;>
            cases decide (s(vstar, p.2) ∈ c.G'.E) <;> rfl
        · have e4 : u = p.1 := by
            rcases hup1 with e | e
            · exact e
            · exact absurd (e.trans h2) huv
          rw [e4, h2]
    have hSu : (alg1Step D Dhat K ν S (p.1, p.2)).det u =
        (S.det u).increment τ (ν u) (if (b && a) then 1 else 0) := by
      rw [← hadd]
      rcases hup1 with e | e
      · rw [e]; exact NodeStableProj.Dev.Proj.step_det_a D Dhat K ν S p.1 p.2 hne12
      · rw [e]; exact NodeStableProj.Dev.Proj.step_det_b D Dhat K ν S p.1 p.2
    have hSv : (alg1Step D Dhat K ν S (p.1, p.2)).det vstar =
        (S.det vstar).increment τ ω (if (b && a) then 1 else 0) := by
      rw [← hadd, ← hνv]
      rcases hvp with e | e
      · rw [e]; exact NodeStableProj.Dev.Proj.step_det_a D Dhat K ν S p.1 p.2 hne12
      · rw [e]; exact NodeStableProj.Dev.Proj.step_det_b D Dhat K ν S p.1 p.2
    have hSw : ∀ w, w ≠ u → w ≠ vstar → (alg1Step D Dhat K ν S (p.1, p.2)).det w = S.det w := by
      intro w hw1 hw2
      refine NodeStableProj.Dev.Proj.step_det_other D Dhat K ν S p.1 p.2 w ?_ ?_
      · intro e
        rcases hcases w (Or.inl e) with h' | h'
        exacts [hw1 h', hw2 h']
      · intro e
        rcases hcases w (Or.inr e) with h' | h'
        exacts [hw1 h', hw2 h']
    have hSudet : (alg1Step D Dhat K ν S (p.1, p.2)).det u = det τ εt (ωM j) (ins b h j ++ [x]) := by
      rw [hSu, hincr u hue hup1, ← hj, hxbit]
    have haflag : a = true → st.dv.flag = false := by
      intro h1
      rw [ha] at h1
      unfold vA at h1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    have hdvc : st.dv.calls + 1 ≤ V.card - 1 := by
      rw [hI.dvcalls]; exact hcnt vstar hv hvp
    have hdv := dv_step D Dhat hDD ω V.card hω st.dv a haflag hdvc hI.dvnat hI.dvle hI.dvlt
    rw [← hτ] at hdv
    obtain ⟨hdv1, hdv2, hdv3, hdv4⟩ := hdv
    rw [hfold, hexec, houts, hsim, hadv]
    refine ⟨?_, ?_, ?_, hcalls, ?_, ?_, ?_, hdv1, hdv2, hdv3, ?_, ?_⟩
    · rw [List.length_append, hI.len, ← hc, nc_snoc, htg]; rfl
    · intro w hw
      change Function.update st.flag u o w = _
      by_cases hwu : w = u
      · subst hwu
        rw [Function.update_self, hSudet]
      · rw [Function.update_of_ne hwu, hSw w hwu (Finset.mem_erase.1 hw).1]
        exact hI.flag w hw
    · intro w hw
      rw [ins_snoc]
      by_cases hwu : w = u
      · subst hwu
        rw [← hj, if_pos rfl, hSudet]
      · have : j ≠ toJ V vstar hne w := fun e =>
          hwu (toJ_inj V vstar hne u w hue hw e).symm
        rw [if_neg this, List.append_nil, hSw w hwu (Finset.mem_erase.1 hw).1]
        exact hI.dets w hw
    · change st.H = _
      rw [hI.edges, NodeStableProj.Dev.Proj.step_H]
      split_ifs
      · rw [Finset.filter_insert, if_neg]
        rw [not_not, Sym2.mem_iff]; exact hvp
      · rfl
    · intro hb
      change st.dv.increment τ ω (if a then 1 else 0) = _
      rw [hSv, hI.dv hb, hb, Bool.true_and]
    · change (st.dv.increment τ ω _).calls = _
      rw [inc_calls, hI.dvcalls, cnt_snoc, if_pos hvp]
    · intro _
      change _ ≤ (st.dv.increment τ ω _).count
      rw [← hdv4, filter_snoc_len]
      push_cast
      refine add_le_add hI.total ?_
      by_cases hd : diff V vstar (bit false, m1, j, o)
      · have haT : a = true := by
          have := bit_ne (a := false) (a' := a) hd
          simpa using this.symm
        simp [hd, haT]
      · simp [hd]; split_ifs <;> norm_num
    · intro j' _
      rw [filter_snoc_len, filter_snoc_len]
      refine add_le_add (hI.each j') ?_
      split_ifs with h1 h2 <;> try omega
      exfalso
      apply h2
      rw [decide_eq_true_eq] at h1 ⊢
      refine ⟨hinv, ?_⟩
      have e : j = j' := h1.2
      rw [← e, hj, toJ_val V vstar hne u hue]
  · -- a pair avoiding v*
    have htg : tg c p = [p.1, p.2] := if_neg hinv
    have hn1 : p.1 ≠ vstar := fun e => hinv (Or.inl e)
    have hn2 : p.2 ≠ vstar := fun e => hinv (Or.inr e)
    have h1e : p.1 ∈ V.erase vstar := Finset.mem_erase.2 ⟨hn1, hpV.1⟩
    have h2e : p.2 ∈ V.erase vstar := Finset.mem_erase.2 ⟨hn2, hpV.2⟩
    set j1 := toJ V vstar hne p.1 with hj1
    set j2 := toJ V vstar hne p.2 with hj2
    have hj12 : j1 ≠ j2 := fun e => hne12 (toJ_inj V vstar hne _ _ h1e h2e e)
    set a := nA c st p with ha
    have hmsg : msg c st p = (a, a) := if_neg hinv
    set m := bit a with hm
    have hx : (if b then m else m) = m := ite_self _
    set o1 := (det τ εt (ωM j1) (ins b h j1 ++ [m])).flag with ho1
    set r1 : Step ↥(V.erase vstar) unitInterval Bool := (m, m, j1, o1) with hr1
    have hexec1 : execution (fun _ => svtMechanism τ εt) (A D Dhat V G G' vstar ω hne) b ωA ωM
        (nc c pre + 1) = h ++ [r1] := by
      have := exec_succ τ εt (A D Dhat V G G' vstar ω hne) b ωA ωM (nc c pre) h hh.symm m m j1
        (by rw [← hys, hq0, hmsg, htg]; rfl)
      rw [hx] at this
      exact this
    set o2 := (det τ εt (ωM j2) (ins b h j2 ++ [m])).flag with ho2
    set r2 : Step ↥(V.erase vstar) unitInterval Bool := (m, m, j2, o2) with hr2
    have hq1 : (A D Dhat V G G' vstar ω hne).query ωA ((h ++ [r1]).map fun r => r.2.2.2)
        = (m, m, j2) := by
      have e : (h ++ [r1]).map (fun r => r.2.2.2) = ys ++ [o1] := by
        rw [List.map_append]; rfl
      rw [e]
      change run c (toJ V vstar hne) (lexPairs V) (ys ++ [o1]) sim0 = _
      have := run_append c (toJ V vstar hne) pre (p :: suf) ys [o1] sim0 hylen
      rw [← hL] at this
      rw [this, run, if_pos (by rw [htg]; simp), ← hst, hmsg, htg]
      rfl
    have hins2 : ins b (h ++ [r1]) j2 = ins b h j2 := by
      rw [ins_snoc, if_neg (show r1.2.2.1 ≠ j2 from hj12), List.append_nil]
    have hexec : execution (fun _ => svtMechanism τ εt) (A D Dhat V G G' vstar ω hne) b ωA ωM
        (nc c (pre ++ [p])) = (h ++ [r1]) ++ [r2] := by
      rw [nc_snoc, htg]
      have := exec_succ τ εt (A D Dhat V G G' vstar ω hne) b ωA ωM (nc c pre + 1) (h ++ [r1])
        hexec1 m m j2 hq1
      rw [hx, hins2] at this
      exact this
    have houts : ((h ++ [r1]) ++ [r2]).map (fun r => r.2.2.2) = ys ++ [o1, o2] := by
      rw [List.map_append, List.map_append, List.append_assoc]; rfl
    have hsim : fin c (pre ++ [p]) (ys ++ [o1, o2]) sim0 = adv c st p [o1, o2] :=
      fin_snoc c pre p ys [o1, o2] sim0 hylen (by rw [htg]; rfl)
    have hadv : adv c st p [o1, o2] =
        { flag := Function.update (Function.update st.flag p.1 o1) p.2 o2
          dv := st.dv
          H := if a then insert s(p.1, p.2) st.H else st.H } := if_neg hinv
    have hadd : NodeStableProj.Dev.Proj.addB K S p.1 p.2 = a := by
      rw [ha]
      unfold NodeStableProj.Dev.Proj.addB nA
      rw [hI.flag p.1 h1e, hI.flag p.2 h2e]
      have e1 : decide (s(p.1, p.2) ∈ K.E) = decide (s(p.1, p.2) ∈ c.G.E) := by
        rw [decide_eq_decide]; exact hKn _ _ hn1 hn2
      rw [e1]
    have hS1 : (alg1Step D Dhat K ν S (p.1, p.2)).det p.1 = det τ εt (ωM j1) (ins b h j1 ++ [m]) := by
      rw [NodeStableProj.Dev.Proj.step_det_a D Dhat K ν S p.1 p.2 hne12, ← hτ, hadd,
        hincr p.1 h1e (Or.inl rfl)]
    have hS2 : (alg1Step D Dhat K ν S (p.1, p.2)).det p.2 = det τ εt (ωM j2) (ins b h j2 ++ [m]) := by
      rw [NodeStableProj.Dev.Proj.step_det_b, ← hτ, hadd, hincr p.2 h2e (Or.inr rfl)]
    have hSw : ∀ w, w ≠ p.1 → w ≠ p.2 → (alg1Step D Dhat K ν S (p.1, p.2)).det w = S.det w :=
      fun w a b => NodeStableProj.Dev.Proj.step_det_other D Dhat K ν S p.1 p.2 w a b
    have hnv : ¬ (vstar = p.1 ∨ vstar = p.2) := by
      rintro (e | e)
      exacts [hn1 e.symm, hn2 e.symm]
    rw [hfold, hexec, houts, hsim, hadv]
    refine ⟨?_, ?_, ?_, hcalls, ?_, ?_, ?_, hI.dvnat, hI.dvle, hI.dvlt, ?_, ?_⟩
    · rw [List.length_append, List.length_append, hI.len, ← hc, nc_snoc, htg]; rfl
    · intro w hw
      change Function.update (Function.update st.flag p.1 o1) p.2 o2 w = _
      by_cases hw2 : w = p.2
      · subst hw2
        rw [Function.update_self, hS2]
      · rw [Function.update_of_ne hw2]
        by_cases hw1 : w = p.1
        · subst hw1
          rw [Function.update_self, hS1]
        · rw [Function.update_of_ne hw1, hSw w hw1 hw2]
          exact hI.flag w hw
    · intro w hw
      rw [ins_snoc, ins_snoc]
      by_cases hw2 : w = p.2
      · subst hw2
        rw [← hj2, if_neg (show r1.2.2.1 ≠ j2 from hj12), if_pos (show r2.2.2.1 = j2 from rfl),
          List.append_nil, hS2]
        rw [show (if b then r2.2.1 else r2.1) = m from hx]
      · have n2 : r2.2.2.1 ≠ toJ V vstar hne w := fun e =>
          hw2 (toJ_inj V vstar hne _ _ h2e hw e).symm
        rw [if_neg n2, List.append_nil]
        by_cases hw1 : w = p.1
        · subst hw1
          rw [← hj1, if_pos (show r1.2.2.1 = j1 from rfl), hS1]
          rw [show (if b then r1.2.1 else r1.1) = m from hx]
        · have n1 : r1.2.2.1 ≠ toJ V vstar hne w := fun e =>
            hw1 (toJ_inj V vstar hne _ _ h1e hw e).symm
          rw [if_neg n1, List.append_nil, hSw w hw1 hw2]
          exact hI.dets w hw
    · change (if a then insert s(p.1, p.2) st.H else st.H) = _
      rw [NodeStableProj.Dev.Proj.step_H, hadd, hI.edges]
      split_ifs
      · rw [Finset.filter_insert, if_pos]
        rw [Sym2.mem_iff]; exact hnv
      · rfl
    · intro hb
      change st.dv = _
      rw [hSw vstar (fun e => hn1 e.symm) (fun e => hn2 e.symm)]
      exact hI.dv hb
    · change st.dv.calls = _
      rw [cnt_snoc, if_neg hnv, add_zero]; exact hI.dvcalls
    · intro _
      have n1 : ¬ diff V vstar r1 := fun h => h rfl
      have n2 : ¬ diff V vstar r2 := fun h => h rfl
      rw [filter_snoc_len, filter_snoc_len, if_neg (by simpa using n1),
        if_neg (by simpa using n2), add_zero, add_zero]
      exact hI.total
    · intro j' _
      have n1 : ¬ (diff V vstar r1 ∧ r1.2.2.1 = j') := fun h => h.1 rfl
      have n2 : ¬ (diff V vstar r2 ∧ r2.2.2.1 = j') := fun h => h.1 rfl
      rw [filter_snoc_len, filter_snoc_len, if_neg (by simpa using n1),
        if_neg (by simpa using n2), add_zero, add_zero, filter_snoc_len]
      exact le_trans (hI.each j') (Nat.le_add_right _ _)

lemma inv_all (hDD : D < Dhat) (hω : Good (((Dhat : ℝ) - D) / 2) V.card ω)
    (hne : (V.erase vstar).Nonempty) (hv : vstar ∈ V) (b : Bool) (K : Graph)
    (hKn : ∀ u w : ℕ, u ≠ vstar → w ≠ vstar → (s(u, w) ∈ K.E ↔ s(u, w) ∈ G.E))
    (hKv : ∀ u w : ℕ, (u = vstar ∨ w = vstar) →
      (s(u, w) ∈ K.E ↔ b = true ∧ s(u, w) ∈ G'.E))
    (ωA : ℕ → unitInterval) (ωM : ↥(V.erase vstar) → ℕ → unitInterval) (ν : ℕ → ℕ → ℝ)
    (hνv : ν vstar = ω)
    (hν : ∀ u (hu : u ∈ V.erase vstar), ∀ l < V.card,
      ν u l = nz εt (ωM (toJ V vstar hne u)) l)
    (pre : List (ℕ × ℕ)) : ∀ suf, lexPairs V = pre ++ suf →
    Inv D Dhat εt V G G' vstar ω b K ωM hne ν pre
      (execution (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt)
        (A D Dhat V G G' vstar ω hne) b ωA ωM (nc (ctx D Dhat G G' vstar ω) pre))
      (fin (ctx D Dhat G G' vstar ω) pre
        ((execution (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt)
          (A D Dhat V G G' vstar ω hne) b ωA ωM (nc (ctx D Dhat G G' vstar ω) pre)).map
            fun r => r.2.2.2) sim0)
      (pre.foldl (alg1Step D Dhat K ν) Alg1State.init) := by
  induction pre using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, fun _ => rfl, rfl,
      ⟨0, by simp [fin, sim0, Detector.init]⟩, by simp [fin, sim0, Detector.init],
      fun _ => ?_, ?_, ?_⟩
    · simp [fin, sim0, Detector.init]; omega
    · intro _; simp [nc, execution, fin, sim0, Detector.init]
    · intro j _; simp [nc, execution]
  | append_singleton pre p ih =>
    intro suf hL
    have hL' : lexPairs V = pre ++ p :: suf := by rw [hL]; simp
    exact inv_step D Dhat εt V G G' vstar ω hDD hω hne hv b K hKn hKv ωA ωM ν hνv hν pre p suf hL'
      (ih _ hL')

end Step

lemma filter_le_one (c : Ctx) (V : Finset ℕ) (w : ℕ) :
    ((lexPairs V).filter fun p => decide (inv c p ∧ oth c p = w)).length ≤ 1 := by
  set l := (lexPairs V).filter fun p => decide (inv c p ∧ oth c p = w) with hl
  have hnd : l.Nodup := (NodeStableProj.Dev.Proj.lexPairs_nodup V).filter _
  rw [← List.toFinset_card_of_nodup hnd, Finset.card_le_one]
  intro p hp q hq
  rw [List.mem_toFinset, hl, List.mem_filter, decide_eq_true_eq] at hp hq
  have a := NodeStableProj.Dev.Proj.lexPairs_lt V p hp.1
  have b := NodeStableProj.Dev.Proj.lexPairs_lt V q hq.1
  obtain ⟨hpi, hpo⟩ := hp.2
  obtain ⟨hqi, hqo⟩ := hq.2
  unfold inv at hpi hqi
  unfold oth at hpo hqo
  apply Prod.ext <;> split_ifs at hpo hqo <;> omega

theorem chk_claim_3_8_of_nonempty (D Dhat : ℕ) (εt : ℝ) (hD : 0 < D) (hDD : D < Dhat) (hεt : 0 < εt)
    (G G' : Graph) (vstar : ℕ) (hGG' : FixedVertexNeighbors G G' vstar)
    (hiso : G.deg vstar = 0) (ω : ℕ → ℝ)
    (hω : Good (((Dhat : ℝ) - D) / 2) G.V.card ω)
    (hne : (G.V.erase vstar).Nonempty) :
    ∃ A : Adversary ↥(G.V.erase vstar) unitInterval Bool Graph,
      IsSparseComposition (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A Dhat ∧
      compositionLaw (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A false =
        projTildeLawFixing D Dhat εt G vstar ω ∧
      compositionLaw (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A true =
        projTildeLawFixing D Dhat εt G' vstar ω := by
  classical
  obtain ⟨hVV, hv, hdel, _⟩ := hGG'
  set Adv := A D Dhat G.V G G' vstar ω hne with hAdv
  set M : ↥(G.V.erase vstar) → Mechanism unitInterval Bool :=
    fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt with hM
  have hE : ∀ e : Sym2 ℕ, vstar ∉ e → (e ∈ G.E ↔ e ∈ G'.E) := by
    intro e he
    have := congrArg (fun H : Graph => e ∈ H.E) hdel
    simpa [Graph.deleteVertex, he] using this
  have hiso' : ∀ e ∈ G.E, vstar ∉ e := by
    intro e he hve
    unfold Graph.deg at hiso
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hiso
    exact hiso he hve
  set K : Bool → Graph := fun b => if b then G' else G with hK
  have hKn : ∀ b, ∀ u w : ℕ, u ≠ vstar → w ≠ vstar → (s(u, w) ∈ (K b).E ↔ s(u, w) ∈ G.E) := by
    intro b u w hu hw
    cases b
    · rfl
    · refine (hE _ ?_).symm
      rw [Sym2.mem_iff]
      rintro (e | e)
      exacts [hu e.symm, hw e.symm]
  have hKv : ∀ b, ∀ u w : ℕ, (u = vstar ∨ w = vstar) →
      (s(u, w) ∈ (K b).E ↔ b = true ∧ s(u, w) ∈ G'.E) := by
    intro b u w huw
    cases b
    · simp only [hK, Bool.false_eq_true, if_false, false_and, iff_false]
      intro h
      refine hiso' _ h ?_
      rw [Sym2.mem_iff]
      rcases huw with e | e
      exacts [Or.inl e.symm, Or.inr e.symm]
    · simp [hK]
  have hmain : ∀ (b : Bool) (ωA : ℕ → unitInterval) (ωM : ↥(G.V.erase vstar) → ℕ → unitInterval),
      compositionOutcome M Adv b (ωA, ωM) = F D Dhat G.V (K b) vstar ω (N εt G.V.card ωM) ∧
      ((execution M Adv b ωA ωM Adv.T).filter fun r => decide (r.1 ≠ r.2.1)).length ≤ Dhat ∧
      ∀ j : ↥(G.V.erase vstar),
        ((execution M Adv b ωA ωM Adv.T).filter
          fun r => decide (r.1 ≠ r.2.1 ∧ r.2.2.1 = j)).length ≤ 1 := by
    intro b ωA ωM
    set ν := nu vstar ω (N εt G.V.card ωM) with hνdef
    have hνv : ν vstar = ω := by simp [hνdef, nu]
    have hν : ∀ u (hu : u ∈ G.V.erase vstar), ∀ l < G.V.card,
        ν u l = nz εt (ωM (toJ G.V vstar hne u)) l := by
      intro u hu l hl
      have h1 := (Finset.mem_erase.1 hu).1
      have h2 := (Finset.mem_erase.1 hu).2
      rw [toJ_val G.V vstar hne u hu, hνdef]
      unfold nu
      rw [Function.update_of_ne h1]
      unfold extendNoise psi
      simp only [dif_pos h2, dif_pos hl, dif_pos hu]
      rfl
    have hI := inv_all D Dhat εt G.V G G' vstar ω hDD hω hne hv b (K b) (hKn b) (hKv b) ωA ωM ν
      hνv hν (lexPairs G.V) [] (by simp)
    refine ⟨?_, ?_, ?_⟩
    · unfold compositionOutcome F
      rw [← hνdef]
      change (G.deleteVertex vstar).withEdges (fin (ctx D Dhat G G' vstar ω) (lexPairs G.V) _ sim0).H
        = (projTilde D Dhat (K b) ν).deleteVertex vstar
      refine Eq.trans (congrArg _ hI.edges) ?_
      have hKV : (K b).V = G.V := by
        cases b
        · rfl
        · exact hVV.symm
      ext1
      · simp [Graph.withEdges, Graph.deleteVertex, projTilde, hKV]
      · ext e
        simp only [Graph.withEdges, Graph.deleteVertex, projTilde, alg1Final, Finset.mem_filter, hKV]
        have : vstar ∉ e → (e ∈ G.E ↔ e ∈ (K b).E) := by
          intro he
          cases b
          · rfl
          · exact hE e he
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, _⟩
          exact ⟨⟨h1, (this h2).1 h3⟩, h2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, h3⟩, (this h3).2 h2, h3⟩
    · have h1 := le_trans (@Inv.total D Dhat εt G.V G G' vstar ω b (K b) ωM hne ν _ _ _ _ hI
        (Classical.decPred _)) hI.dvle
      have h2 : ((execution M Adv b ωA ωM Adv.T).filter
          fun r => decide (diff G.V vstar r)).length ≤ Dhat :=
        (Nat.cast_le (α := ℝ)).1 h1
      unfold diff at h2
      convert h2
    · intro j
      have h2 := le_trans (@Inv.each D Dhat εt G.V G G' vstar ω b (K b) ωM hne ν _ _ _ _ hI j
        (Classical.decPred _)) (filter_le_one _ G.V j.1)
      unfold diff at h2
      change (List.filter _ (execution M Adv b ωA ωM Adv.T)).length ≤ 1 at h2
      convert h2
  have hout : ∀ b, compositionOutcome M Adv b
      = fun w => F D Dhat G.V (K b) vstar ω (N εt G.V.card w.2) := by
    intro b
    funext w
    exact (hmain b w.1 w.2).1
  have hlaw : ∀ b, compositionLaw M Adv b =
      (Measure.pi fun _ : ↥(G.V.erase vstar) => rowLaw εt G.V.card).map
        (F D Dhat G.V (K b) vstar ω) := by
    intro b
    unfold compositionLaw
    rw [hout b, ← law_tape εt hεt G.V.card, Measure.map_map (measurable_F _ _ _ _ _ _)
      (g := F D Dhat G.V (K b) vstar ω)
      (f := fun w : (ℕ → unitInterval) × (↥(G.V.erase vstar) → ℕ → unitInterval) =>
        N εt G.V.card w.2) ((measurable_N _ _).comp measurable_snd)]
    rfl
  refine ⟨Adv, ⟨fun b => ?_, fun b ωA ωM => ?_⟩, ?_, ?_⟩
  · rw [hout b]
    exact (measurable_F _ _ _ _ _ _).comp ((measurable_N _ _).comp measurable_snd)
  · refine ⟨?_, fun j => ?_⟩
    · convert (hmain b ωA ωM).2.1
    · convert (hmain b ωA ωM).2.2 j
  · rw [hlaw false]
    exact (law_noise D Dhat εt hεt G.V G vstar ω).symm
  · rw [hlaw true]
    unfold projTildeLawFixing
    rw [← hVV]
    exact (law_noise D Dhat εt hεt G.V G' vstar ω).symm

end NodeStableProj.Dev.C38P
end

theorem solution : type_of% @NodeStableProj.Dev.C38P.chk_claim_3_8_of_nonempty := @NodeStableProj.Dev.C38P.chk_claim_3_8_of_nonempty
