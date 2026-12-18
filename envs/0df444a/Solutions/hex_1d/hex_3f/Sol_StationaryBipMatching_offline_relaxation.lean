-- Prove2me | solution 1 for StationaryBipMatching.offline_relaxation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:56:45.985317+00:00
-- url     : https://prove2.me/submissions/bef643b6-f08a-4189-becb-215b6c2798e9

import Definitions.hex_ba.hex_8f.Def_DynStochMatching_Reward_Compatibility
import Definitions.hex_4a.hex_c5.Def_DynStochMatching_Reward_Counts
import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP
import Theorems.hex_d5.hex_00.Thm_StationaryBipMatching_offline_dual_certificate
import Theorems.hex_35.hex_07.Thm_StationaryBipMatching_subset_arrival_opportunities

/- The canonical marked-arrival, compensation, and finite-horizon matching-count lemmas
below are reused from the verified Prove2Me solution of DynStochMatching.Reward.theorem_2,
Apache-2.0. The projection to the present bipartite-asymmetric market follows Appendix C.1. -/

namespace DynCore
abbrev State (n : ℕ) := Fin n → ℕ
end DynCore
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section


abbrev Seed := ℕ × ℕ
abbrev unitLaw := expMeasure 1
instance unit_prob : IsProbabilityMeasure unitLaw := isProbabilityMeasure_expMeasure (by norm_num)
instance seed_prob : IsProbabilityMeasure seedLaw := by unfold seedLaw;infer_instance

def setAt (i : Seed) (ω : RandomSeeds) (x : ℝ) := Function.update ω i x

@[fun_prop] lemma measurable_setAt (i : Seed) :
    Measurable (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases e : j=i
  · simp [setAt,e]
    exact measurable_snd
  simp [setAt,Function.update_of_ne e]
  fun_prop

lemma pres_setAt (i : Seed) :
    MeasurePreserving (fun p : RandomSeeds × ℝ => setAt i p.1 p.2)
      (seedLaw.prod unitLaw) seedLaw := by
  refine ⟨measurable_setAt i, Measure.eq_infinitePi (fun _ : Seed => unitLaw) ?_⟩
  intro s t h
  rw [Measure.map_apply (measurable_setAt i) (MeasurableSet.pi s.countable_toSet fun j hj => h j)]
  have hM (u : Finset Seed) : seedLaw ((u : Set Seed).pi t) = ∏ j ∈ u, unitLaw (t j) :=
    Measure.infinitePi_pi (fun _ : Seed => unitLaw) (fun j _ => h j)
  by_cases hi : i ∈ s
  · have he : (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) ⁻¹' (s : Set Seed).pi t =
        ((s.erase i : Finset Seed) : Set Seed).pi t ×ˢ t i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro hp
        exact ⟨fun j hj => by simpa [setAt,Function.update_of_ne hj.1] using hp j hj.2,
          by simpa [setAt] using hp i hi⟩
      · rintro ⟨ha, hb⟩ j hj
        by_cases e : j = i
        · subst j; simpa [setAt] using hb
        · simpa [setAt,Function.update_of_ne e] using ha j ⟨e,hj⟩
    rw [he, Measure.prod_prod, hM, Finset.prod_erase_mul _ _ hi]
  have he : (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) ⁻¹' (s : Set Seed).pi t =
        (s : Set Seed).pi t ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp [setAt,Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  rw [he, Measure.prod_prod, hM, measure_univ, mul_one]

lemma tail {x : ℝ} (hx : 0 ≤ x) : unitLaw.real (Set.Ioi x) = Real.exp (-x) := by
  rw [←Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq (by norm_num), if_pos hx, one_mul]
  ring

theorem coin {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((expMeasure 1) {x : ℝ | Real.exp (-x) < u}).toReal = u := by
  rcases hu.eq_or_lt with e|hu
  · subst u
    simp [Real.exp_pos, not_lt_of_ge (Real.exp_pos _).le]
  have h : {x : ℝ | Real.exp (-x) < u} = Set.Ioi (-Real.log u) := by
    ext x; simp only [Set.mem_setOf_eq,Set.mem_Ioi]
    rw [←Real.exp_log hu,Real.log_exp,Real.exp_lt_exp];constructor <;>intro h <;>linarith
  rw [h,←measureReal_def,tail (neg_nonneg.mpr (Real.log_nonpos hu.le hu')),neg_neg,Real.exp_log hu]
lemma cat_spec {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin n) {u : ℝ}
    (hu : 0 ≤ u) :
    categorical n p u = some i ↔
      u < ∑ j ∈ Finset.Iic i, p j ∧ ¬u < ∑ j ∈ Finset.Iio i, p j := by
  have he (b : Fin n) : (Finset.univ.filter fun j => j ≤ b) = Finset.Iic b := by ext; simp
  have ha (a b : List (Fin n)) (h : List.finRange n = a ++ i :: b) (j : Fin n) :
      j ∈ a ↔ j < i := by
    have H := List.pairwise_lt_finRange n
    rw [h,List.pairwise_append,List.pairwise_cons] at H
    refine ⟨fun hj => H.2.2 j hj i (by simp),fun hj => ?_⟩
    have hm := List.mem_finRange j
    rw [h,List.mem_append,List.mem_cons] at hm
    exact hm.resolve_right (fun e => hj.not_ge (e.elim Eq.ge fun e' => (H.2.1.1 j e').le))
  simp only [categorical,List.find?_eq_some_iff_append, decide_eq_true_eq, he,
    Bool.not_eq_true',decide_eq_false_iff_not]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,b,h,hb⟩
    by_cases hi : (Finset.Iio i).Nonempty
    · let j := (Finset.Iio i).max' hi
      have hj : j < i := Finset.mem_Iio.mp (Finset.max'_mem _ hi)
      have h' : Finset.Iio i = Finset.Iic j := by
        ext k
        exact ⟨fun hk => Finset.mem_Iic.mpr (Finset.le_max' _ _ hk),
          fun hk => Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hj)⟩
      rw [h'];exact hb j ((ha a b h j).mpr hj)
    rw [Finset.not_nonempty_iff_eq_empty.mp hi,Finset.sum_empty]; exact hu.not_gt
  · intro h
    obtain ⟨a,b,e⟩ := List.append_of_mem (List.mem_finRange i)
    refine ⟨a,b,e, fun j hj hlt => h (lt_of_lt_of_le hlt ?_)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt ((ha a b e j).mp hj)))
      (fun k _ _ => hp k)

theorem cat_prob {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (i : Fin n) :
    ((expMeasure 1) {x : ℝ | categorical n p (Real.exp (-x)) = some i}).toReal = p i := by
  let L (s : Finset (Fin n)) := {x : ℝ | Real.exp (-x) < ∑ j ∈ s, p j}
  have hL (s : Finset (Fin n)) : unitLaw.real (L s) = ∑ j ∈ s, p j :=
    coin (Finset.sum_nonneg fun j _ => hp j)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun j _ _ => hp j).trans hs.le)
  have e : {x : ℝ | categorical n p (Real.exp (-x)) = some i} =
      L (Finset.Iic i) \ L (Finset.Iio i) := by
    ext x;exact cat_spec hp i (Real.exp_pos _).le
  have hsub : L (Finset.Iio i) ⊆ L (Finset.Iic i) := fun _ hx =>
    lt_of_lt_of_le hx (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Iio_subset_Iic_self) (fun j _ _ => hp j))
  rw [e, ←measureReal_def, measureReal_diff hsub
    (measurableSet_lt (by fun_prop) measurable_const),hL,hL,Finset.Iic_eq_cons_Iio,
    Finset.sum_cons,add_sub_cancel_right]

lemma pos_seed : ∀ᵐ x ∂unitLaw, 0 < x := by
  rw [ae_iff_prob_eq_one (show Measurable (fun x : ℝ => 0 < x) by fun_prop)]
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact (tail (x:=0) le_rfl).trans (by simp)

lemma pos_all : ∀ᵐ ω ∂seedLaw, ∀ i, 0 < ω i := by
  rw [ae_all_iff];intro i
  have h := (pres_setAt i).quasiMeasurePreserving
  have hp : MeasurePreserving (fun ω : RandomSeeds => ω i) seedLaw unitLaw :=
    measurePreserving_eval_infinitePi (fun _ : Seed => unitLaw) i
  exact hp.quasiMeasurePreserving.ae pos_seed
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

lemma affine_lintegral {r : ℝ} (hr : 0 < r) (a : ℝ)
    {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (a + x / r)) = ENNReal.ofReal r * ∫⁻ t, F t := by
  have he : Measure.map (fun x : ℝ => a + x / r) volume =
      ENNReal.ofReal r • (volume : Measure ℝ) := by
    simp only [div_eq_mul_inv]
    change Measure.map ((fun x : ℝ => a + x) ∘ fun x => x * r⁻¹) volume = _
    rw [←Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_right
      (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr, Measure.map_smul, map_add_left_eq_self]
  rw [←lintegral_map hf (by fun_prop),he,lintegral_smul_measure];rfl

lemma density_meas : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal

lemma ae_ne_const (c : ℝ) : ∀ᵐ x ∂unitLaw, x ≠ c := by
  exact (ae_withDensity_iff density_meas).2 <|
    (show ∀ᵐ x : ℝ, x ≠ c by simp [ae_iff]).mono fun _ hx _ => hx

lemma hazard {r : ℝ} (hr : 0 < r) (a : ℝ) {F : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y → F (a+x/r) y = F (a+x/r) x) :
    (∫⁻ x, F (a+x/r) x ∂unitLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ y, (if a < t ∧ t < a+y/r then F t y else 0) ∂unitLaw := by
  have Hm : Measurable (fun q : ℝ × ℝ =>
      if a < q.1 ∧ q.1 < a+q.2/r then F q.1 q.2 else 0) := by
    exact Measurable.ite (by measurability) hf measurable_const
  have hmp := Measurable.lintegral_prod_right (ν:=unitLaw)
    (f:=fun t y => if a < t ∧ t < a+y/r then F t y else 0) Hm
  have hmf : Measurable (fun x => F (a+x/r) x) :=
    hf.comp (show Measurable fun x : ℝ => (a+x/r,x) by fun_prop)
  rw [←affine_lintegral hr a hmp]
  change (∫⁻ x, F (a+x/r) x ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume density_meas hmf]
  apply lintegral_congr_ae
  filter_upwards [(ae_withDensity_iff (μ := volume) density_meas).mp h,
    (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])] with x hx hx0
  simp only [Pi.mul_apply]
  rcases lt_or_gt_of_ne hx0 with hl|hl
  · simp [exponentialPDF_of_neg hl,show ¬a < a+x/r by
       have := div_neg_of_neg_of_pos hl hr;linarith]
  have hx' := hx (by rw [exponentialPDF_of_nonneg hl.le];positivity)
  have he : exponentialPDF 1 x = unitLaw (Set.Ioi x) := by
    rw [exponentialPDF_of_nonneg hl.le, one_mul, one_mul, ←tail hl.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have he' : (∫⁻ y, (if x < y then F (a+x/r) x else 0) ∂unitLaw) =
      F (a+x/r) x * unitLaw (Set.Ioi x) := by
    change (∫⁻ y, (Set.Ioi x).indicator (fun _ => F (a+x/r) x) y ∂unitLaw) = _
    rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const]
  rw [he,mul_comm,←he']
  apply lintegral_congr_ae
  filter_upwards [hx'] with y hy
  simp only [add_lt_add_iff_left,div_lt_div_iff_of_pos_right hr, lt_add_iff_pos_right,
    div_pos hl hr, true_and]
  by_cases e : x < y
  · simp [e,hy e]
  simp [e]

lemma refresh (i : Seed) {g : RandomSeeds → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, g ω ∂seedLaw) = ∫⁻ ω, ∫⁻ x, g (setAt i ω x) ∂unitLaw ∂seedLaw := by
  rw [← (pres_setAt i).lintegral_comp hg]
  exact lintegral_prod _ (hg.comp (measurable_setAt i)).aemeasurable

lemma refreshed (i : Seed) {P : RandomSeeds → Prop} (h : ∀ᵐ ω ∂seedLaw, P ω) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, P (setAt i ω x) :=
  Measure.ae_ae_of_ae_prod ((pres_setAt i).quasiMeasurePreserving.ae h)

lemma compensate (i : Seed) {r : ℝ} (hr : 0 < r)
    {A : RandomSeeds → ℝ} (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      F (A ω+x/r) (setAt i ω y) = F (A ω+x/r) (setAt i ω x)) :
    (∫⁻ ω, F (A ω+ω i/r) ω ∂seedLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ ω, (if A ω < t ∧ t < A ω+ω i/r then F t ω else 0) ∂seedLaw := by
  let f (t : ℝ) (ω : RandomSeeds) :=
    if A ω < t ∧ t < A ω+ω i/r then F t ω else 0
  have mf : Measurable (Function.uncurry f) := by
    exact Measurable.ite (by measurability) hf measurable_const
  have mg : Measurable (fun ω : RandomSeeds => F (A ω+ω i/r) ω) :=
    hf.comp (show Measurable (fun ω : RandomSeeds => (A ω+ω i/r,ω)) by fun_prop)
  have mz : Measurable (fun ω => ∫⁻ t, f t ω) :=
    Measurable.lintegral_prod_right (f:=fun ω t => f t ω) (mf.comp measurable_swap)
  rw [lintegral_lintegral_swap (f:=f) mf.aemeasurable, refresh i mg, refresh i mz,
    ← lintegral_const_mul _ (Measurable.lintegral_prod_right (ν:=unitLaw)
      (f:=fun ω x => ∫⁻ t, f t (setAt i ω x)) (mz.comp (measurable_setAt i)))]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  let g (t y : ℝ) := F t (setAt i ω y)
  have me : Measurable (fun y => setAt i ω y) :=
    (measurable_setAt i).comp (measurable_const.prodMk measurable_id)
  have mg' : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.prodMk (me.comp measurable_snd))
  have mf' : Measurable (Function.uncurry fun y t => f t (setAt i ω y)) :=
    mf.comp (measurable_snd.prodMk (me.comp measurable_fst))
  rw [lintegral_lintegral_swap mf'.aemeasurable]
  simpa only [f,g,e,show ∀ v, setAt i ω v i = v by simp [setAt]]
    using hazard hr (A ω) mg' hω

lemma factor (i : Seed) {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt i ω u) = G ω)
    {P : ℝ → Prop} [DecidablePred P] (hp : MeasurableSet {u | P u}) :
    (∫⁻ ω, (if P (ω i) then G ω else 0) ∂seedLaw) =
      unitLaw {u | P u} * ∫⁻ ω, G ω ∂seedLaw := by
  have mp : MeasurableSet {ω : RandomSeeds | P (ω i)} := hp.preimage (measurable_pi_apply i)
  have mq : Measurable (fun ω : RandomSeeds => if P (ω i) then G ω else 0) := Measurable.ite mp hg measurable_const
  rw [refresh i mq,
    ←lintegral_const_mul _ hg]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  have he : (∫⁻ u, {u | P u}.indicator (fun _ => G ω) u ∂unitLaw) =
      unitLaw {u | P u} * G ω := by
    rw [lintegral_indicator hp,setLIntegral_const,mul_comm]
  rw [←he]
  apply lintegral_congr_ae
  filter_upwards [hω] with u hu
  rw [hu];simp [setAt,Set.indicator]

end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω : RandomSeeds}

abbrev total (D : Instance n) := totalArrivalRate D.toMarkedPoissonData
abbrev arr (D : Instance n) := arrivalTime D.toMarkedPoissonData
abbrev kind (D : Instance n) := arrivalType D.toMarkedPoissonData
abbrev dep (D : Instance n) := departureTime D
abbrev μ (D : Instance n) (i : Fin n) := finiteDeathRate (D.lifetime i)
def beginAt (D : Instance n) (ω : RandomSeeds) (k : ℕ) :=
  ∑ q ∈ Finset.range k, ω (q,0) / total D

def Positive (ω : RandomSeeds) := ∀ i, 0 < ω i

structure Path (D : Instance n) (ω : RandomSeeds) : Prop where
  pos : Positive ω
  birth : ∀ k, 0 < arr D ω k
  strict : StrictMono (arr D ω)
  typ : ∀ k, ∃ i, kind D ω k = some i
  grows : Tendsto (arr D ω) atTop atTop
  dep_arr : ∀ k m, k ≠ m → dep D ω k ≠ arr D ω m
  dep_dep : ∀ k m, k ≠ m → dep D ω k ≠ dep D ω m
lemma total_pos (D : Instance n) (hn : 0 < n) : 0 < total D := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact Finset.sum_pos (fun i _ => D.positive i) Finset.univ_nonempty

lemma arr_eq (D : Instance n) (ω : RandomSeeds) (k : ℕ) :
    arr D ω k = beginAt D ω k + ω (k,0) / total D :=
  Finset.sum_range_succ _ k

lemma arr_pos (D : Instance n) (hn : 0 < n) (hω : Positive ω) (k : ℕ) : 0 < arr D ω k := by
  rw [arr_eq]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ =>
    (div_pos (hω _) (total_pos D hn)).le) (div_pos (hω _) (total_pos D hn))

lemma arr_strict (D : Instance n) (hn : 0 < n) (hω : Positive ω) : StrictMono (arr D ω) := by
  apply strictMono_nat_of_lt_succ;intro k
  rw [arr_eq D ω (k+1)]
  exact lt_add_of_pos_right _ (div_pos (hω _) (total_pos D hn))

lemma kind_some (D : Instance n) (hn : 0 < n) (hω : Positive ω) (k : ℕ) :
    ∃ i, kind D ω k = some i := by
  by_contra! h
  have hn' : kind D ω k = none := by
    cases e : kind D ω k with
    | some i => exact False.elim (h i e)
    | none => rfl
  let i : Fin n := ⟨n-1,by omega⟩
  unfold kind arrivalType categorical at hn'
  rw [List.find?_eq_none] at hn'
  have hi := hn' i (List.mem_finRange i)
  have he : Finset.univ.filter (fun j => j ≤ i) = Finset.univ := by
    ext j;simp [i,Fin.le_def];omega
  simp only [he, ←Finset.sum_div,decide_eq_true_eq] at hi
  change ¬Real.exp (-ω (k,1)) < total D / total D at hi
  rw [div_self (total_pos D hn).ne',Real.exp_lt_one_iff,neg_neg_iff_pos] at hi
  exact hi (hω _)

lemma dep_eq {i : Fin n} {k : ℕ} (h : kind D ω k = some i) :
    dep D ω k = arr D ω k + ω (k,2) / μ D i := by
  unfold dep departureTime
  rw [show arrivalType _ _ _ = some i from h]
  cases e : D.lifetime i <;> simp [arr,μ,e,finiteDeathRate,lifetimeDuration]

lemma dep_ge (D : Instance n) (hω : Positive ω) (k : ℕ) :
    arr D ω k ≤ dep D ω k := by
  unfold dep departureTime
  split
  · rename_i i _
    cases D.lifetime i with
    | immediate => simp [lifetimeDuration,arr]
    | exponential r hr => exact le_add_of_nonneg_right (div_pos (hω _) hr).le
  · simp [arr]
instance opt_meas {α : Type} : MeasurableSpace (Option α) := ⊤
instance opt_smc {α : Type} : MeasurableSingletonClass (Option α) := ⟨fun _ => trivial⟩

@[fun_prop] lemma arr_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => arr D ω k) := by unfold arr arrivalTime;fun_prop

@[fun_prop] lemma begin_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => beginAt D ω k) := by unfold beginAt;fun_prop

@[fun_prop] lemma cat_meas (n : ℕ) (p : Fin n → ℝ) :
    Measurable (categorical n p) := by
  unfold categorical
  induction List.finRange n with
  | nil => exact measurable_const
  | cons i l ih =>
    simp only [List.find?_cons,Bool.decide_eq_true]
    have hb (z : Prop) [Decidable z] (v : Option (Fin n)) :
        (match decide z with | true => some i | false => v) = if z then some i else v := by
      by_cases hz : z <;> simp [hz]
    convert (Measurable.ite (p:=fun u => u < ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), p j)
      (by measurability) (measurable_const (a:=some i)) ih) using 1
    funext u; split <;> simp_all
    infer_instance

@[fun_prop] lemma kind_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => kind D ω k) := by unfold kind arrivalType;fun_prop
@[fun_prop] lemma dep_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => dep D ω k) := by
  let f (p : ℝ × Option (Fin n)) := match p.2 with
    | some i => lifetimeDuration (D.lifetime i) p.1
    | none => (0 : ℝ)
  have mf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_|i)
    · exact measurable_const
    · cases e : D.lifetime i <;>simp [f,e,lifetimeDuration] <;> fun_prop
  exact (arr_meas D k).add (mf.comp ((measurable_pi_apply (k,2)).prodMk (kind_meas D k)))

lemma seed_large : ∀ᵐ ω ∂seedLaw, ∀ m : ℕ, ∃ k : ℕ, (m : ℝ) < ω (k,0) := by
  apply ae_all_iff.mpr;intro m
  rw [ae_iff]
  have hp : unitLaw (Set.Iic m) < 1 := by
    rw [←ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top,ENNReal.toReal_one,
      ← measureReal_def,←cdf_eq_real, cdf_expMeasure_eq (by norm_num), if_pos (Nat.cast_nonneg _)]
    exact sub_lt_self _ (Real.exp_pos _)
  apply le_zero_iff.mp
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
  intro j
  let s := (Finset.range j).image (fun k : ℕ => (k,(0 : ℕ)))
  have h := Measure.infinitePi_pi (fun _ : Seed => unitLaw)
    (s:=s) (t:=fun _ => Set.Iic (m : ℝ)) (fun _ _ => measurableSet_Iic)
  have sc : s.card = j := by simp [s,Finset.card_image_of_injective _ (show Function.Injective
    (fun k : ℕ => (k,(0 : ℕ))) from fun _ _ h => (Prod.mk.inj h).1)]
  rw [Finset.prod_const,sc] at h
  rw [←h]
  apply measure_mono
  intro ω hω i hi
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  exact le_of_not_gt fun hk => hω ⟨k,hk⟩

lemma grows_seed (D : Instance n) (hn : 0 < n) :
    ∀ᵐ ω ∂seedLaw, Tendsto (arr D ω) atTop atTop := by
  filter_upwards [pos_all,seed_large] with ω hw hm
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨m, hmt⟩ := exists_nat_gt (t * total D)
  obtain ⟨k, hkm⟩ := hm m
  filter_upwards [eventually_ge_atTop k] with j hj
  apply le_trans _ ((arr_strict D hn hw).monotone hj)
  rw [arr_eq]
  apply le_add_of_nonneg_of_le
  · exact Finset.sum_nonneg fun _ _ => (div_pos (hw _) (total_pos D hn)).le
  exact (le_div_iff₀ (total_pos D hn)).2 (hmt.trans hkm).le

lemma avoids (i : Seed) (A : RandomSeeds → ℝ) (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω) :
    ∀ᵐ ω ∂seedLaw, ω i ≠ A ω := by
  have hm : MeasurableSet {ω : RandomSeeds | ω i ≠ A ω} :=
    (measurableSet_eq_fun (measurable_pi_apply i) ha).compl
  rw [←(pres_setAt i).map_eq,ae_map_iff (measurable_setAt i).aemeasurable hm,
    Measure.ae_prod_iff_ae_ae (p:=fun z => setAt i z.1 z.2 i ≠ A (setAt i z.1 z.2)) (hm.preimage (measurable_setAt i))]
  simp only [e,show ∀ ω v, setAt i ω v i = v by simp [setAt]]
  exact Eventually.of_forall fun ω => ae_ne_const (A ω)

lemma begin_set (D : Instance n) (ω : RandomSeeds) (k : ℕ) (v : ℝ) :
    beginAt D (setAt (k,0) ω v) k = beginAt D ω k := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [setAt,Function.update_of_ne (show (j,0) ≠ (k,(0:ℕ)) by
    simp [(Finset.mem_range.mp hj).ne])]

lemma arr_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 0 ∨ m < k) : arr D (setAt (k,b) ω v) m = arr D ω m := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  simp [setAt,Function.update_of_ne (show (j,0) ≠ (k,b) by simp;omega)]

lemma kind_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 1 ∨ m ≠ k) : kind D (setAt (k,b) ω v) m = kind D ω m := by
  simp [kind, arrivalType,setAt,Function.update_of_ne (show (m,1) ≠ (k,b) by simp;omega)]

lemma dep_set (D : Instance n) (ω : RandomSeeds) {k m b : ℕ} (v : ℝ)
    (h : b ≠ 0 ∨ m < k) (h' : b ≠ 1 ∨ m ≠ k) (h'' : b ≠ 2 ∨ m ≠ k) :
    dep D (setAt (k,b) ω v) m = dep D ω m := by
  unfold dep departureTime
  rw [show arrivalTime _ _ _ = _ from arr_set (m:=m) (k:=k) (b:=b) D ω v h,
      show arrivalType _ _ _ = _ from kind_set (m:=m) (k:=k) (b:=b) D ω v h']
  simp [setAt,Function.update_of_ne (show (m,2) ≠ (k,b) by simp;omega),arr,kind]

lemma collision_ae (D : Instance n) (k : ℕ) (A : RandomSeeds → ℝ) (ha : Measurable A)
    (e : ∀ ω x, A (setAt (k,2) ω x) = A ω) :
    ∀ᵐ ω ∂seedLaw, ∀ i, kind D ω k = some i → 0 < μ D i → dep D ω k ≠ A ω := by
  apply ae_all_iff.mpr;intro i
  filter_upwards [avoids (k,2) (fun ω => (A ω-arr D ω k)*μ D i) (by fun_prop)
    (by intro ω x; rw [e,arr_set D ω x (Or.inl (by decide))])] with ω h hi hh
  rw [dep_eq hi]
  intro he
  exact h ((div_eq_iff hh.ne').mp (show ω (k,2)/μ D i = A ω-arr D ω k by linarith))

lemma dep_dichotomy {k : ℕ} {i : Fin n} (hi : kind D ω k = some i) :
    dep D ω k = arr D ω k ∨ 0 < μ D i := by
  rw [dep_eq hi];cases e : D.lifetime i <;> simp [μ,e,finiteDeathRate, *]

theorem path_ae (D : Instance n) (hn : 0 < n) : ∀ᵐ ω ∂seedLaw, Path D ω := by
  have ha : ∀ᵐ ω ∂seedLaw, ∀ k m, k ≠ m → dep D ω k ≠ arr D ω m := by
    apply ae_all_iff.mpr;intro k;apply ae_all_iff.mpr;intro m
    filter_upwards [pos_all,collision_ae D k (fun ω => arr D ω m) (arr_meas D m)
      (fun ω x => arr_set D ω x (.inl (by decide)))] with ω hω hs hkm
    obtain ⟨i,hi⟩ := kind_some D hn hω k
    rcases dep_dichotomy hi with h|h
    · rw [h];exact (arr_strict D hn hω).injective.ne hkm
    exact hs i hi h
  have hb : ∀ᵐ ω ∂seedLaw, ∀ k m, k ≠ m → dep D ω k ≠ dep D ω m := by
    apply ae_all_iff.mpr;intro k;apply ae_all_iff.mpr;intro m
    by_cases e : k = m
    · simp [e]
    filter_upwards [pos_all,ha,collision_ae D k (fun ω => dep D ω m) (dep_meas D m)
      (fun ω x => dep_set D ω x (.inl (by decide)) (.inl (by decide)) (.inr (Ne.symm e)))]
      with ω hω hh hs hkm
    obtain ⟨i,hi⟩ := kind_some D hn hω k
    rcases dep_dichotomy hi with h|h
    · rw [h];exact (hh m k (Ne.symm e)).symm
    exact hs i hi h
  filter_upwards [pos_all,grows_seed D hn, ha,hb] with ω hw hg ha' hb'
  exact ⟨hw,arr_pos D hn hw,arr_strict D hn hw,kind_some D hn hw,hg,ha',hb'⟩

lemma compensate_le (i : Seed) {r : ℝ} (hr : 0 < r)
    {A : RandomSeeds → ℝ} (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      F (A ω+x/r) (setAt i ω y) = F (A ω+x/r) (setAt i ω x)) :
    (∫⁻ ω, F (A ω+ω i/r) ω ∂seedLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ ω, (if A ω < t ∧ t ≤ A ω+ω i/r then F t ω else 0) ∂seedLaw := by
  rw [compensate i hr ha e hf h]
  congr 1
  refine lintegral_congr_ae (Eventually.of_forall fun t => lintegral_congr_ae ?_)
  filter_upwards [avoids i (fun ω => (t-A ω)*r) (by fun_prop)
    (fun ω x => by rw [e])] with ω hω
  have hne : t ≠ A ω + ω i/r := fun he =>
    hω ((div_eq_iff hr.ne').mp (by linarith))
  simp only [le_iff_lt_or_eq,or_iff_left hne]
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t : ℝ}

structure Prior (D : Instance n) (b : Bool) (t : ℝ) (ω η : RandomSeeds) : Prop where
  birth : ∀ k, arr D ω k < t ∨ arr D η k < t →
    arr D ω k = arr D η k ∧ kind D ω k = kind D η k
  leave : ∀ k, dep D ω k < t ∨ dep D η k < t → dep D ω k = dep D η k
  coins : ∀ k l, b = false ∨ arr D ω k < t → ω (k,l+3) = η (k,l+3)

structure Predict {α : Type} [MeasurableSpace α] (D : Instance n) (b : Bool)
    (F : ℝ → RandomSeeds → α) : Prop where
  meas : Measurable (Function.uncurry F)
  inv : ∃ S : Set RandomSeeds, (∀ᵐ ω ∂seedLaw, ω ∈ S) ∧
    ∀ t ω η, ω ∈ S → η ∈ S → Prior D b t ω η → F t ω = F t η

lemma Prior.of_birth {b : Bool} {k : ℕ} (hw : Path D ω) (he : Path D η)
    (h : t ≤ arr D ω k) (h' : t ≤ arr D η k)
    (h1 : ∀ l < k, arr D ω l = arr D η l)
    (h2 : ∀ l < k, kind D ω l = kind D η l)
    (h3 : ∀ l < k, dep D ω l = dep D η l)
    (h4 : ∀ m l, b = false ∨ m < k → ω (m,l+3) = η (m,l+3)) :
    Prior D b t ω η := by
  have hc {m : ℕ} (ha : arr D ω m < t ∨ arr D η m < t) : m < k := by
    rcases ha with hm|hm
    · exact hw.strict.lt_iff_lt.mp (hm.trans_le h)
    · exact he.strict.lt_iff_lt.mp (hm.trans_le h')
  exact ⟨fun m hm => ⟨h1 m (hc hm),h2 m (hc hm)⟩,fun m hm => h3 m (hc
    (hm.imp (lt_of_le_of_lt (dep_ge D hw.pos m)) (lt_of_le_of_lt (dep_ge D he.pos m)))),
    fun m l hm => h4 m l (hm.imp_right (fun hm' => hc (.inl hm')))⟩

lemma Prior.trans {b : Bool} {ζ : RandomSeeds} (h : Prior D b t ω η)
    (e : Prior D b t η ζ) : Prior D b t ω ζ := by
  have hh (k : ℕ) (hh' : arr D ω k < t ∨ arr D ζ k < t) : arr D η k < t := by
    rcases hh' with a|a
    · rwa [← (h.birth k (.inl a)).1]
    rwa [(e.birth k (.inr a)).1]
  refine ⟨fun k hk => ?_,fun k hk => ?_,fun k l hk => (h.coins _ _ hk).trans
    (e.coins _ _ (hk.imp_right fun hm => hh k (.inl hm)))⟩
  · exact ⟨((h.birth k (.inr (hh k hk))).1).trans (e.birth k (.inl (hh k hk))).1,
      ((h.birth k (.inr (hh k hk))).2).trans (e.birth k (.inl (hh k hk))).2⟩
  · have ha : dep D η k < t := by
      rcases hk with a|a
      · rwa [← h.leave k (.inl a)]
      rwa [e.leave k (.inr a)]
    exact (h.leave k (.inr ha)).trans (e.leave k (.inl ha))

lemma Prior.change {b : Bool} {k c : ℕ} (v : ℝ) (hw : Path D ω)
    (he : Path D (setAt (k,c) ω v)) (h : t ≤ arr D ω k)
    (h' : t ≤ arr D (setAt (k,c) ω v) k) (hc : c < 3 ∨ b = true) :
    Prior D b t (setAt (k,c) ω v) ω := by
  apply of_birth he hw h' h
  · exact fun m hm => arr_set D ω v (.inr hm)
  · exact fun m hm => kind_set D ω v (.inr hm.ne)
  · exact fun m hm => dep_set D ω v (.inr hm) (.inr hm.ne) (.inr hm.ne)
  · intro m l hm
    exact Function.update_of_ne (show (m,l+3) ≠ (k,c) by
      simp;rcases hc with hc|hc
      · omega
      · simp [hc] at hm;omega) _ _

lemma Prior.swap {b : Bool} (h : Prior D b t ω η) : Prior D b t η ω :=
  ⟨fun k hk => ⟨(h.birth k hk.symm).1.symm,(h.birth k hk.symm).2.symm⟩,
   fun k hk => (h.leave k hk.symm).symm, fun k l hk =>
     (h.coins k l (hk.imp_right fun a => ((h.birth k (.inr a)).1.symm ▸ a))).symm⟩

lemma birth_comp {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) :
    (∫⁻ ω, F (arr D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (total D) * ∫⁻ t, ∫⁻ ω, (if beginAt D ω k < t ∧ t ≤ arr D ω k
        then F t ω else 0) ∂seedLaw := by
  have hr := total_pos D hn
  simp only [arr_eq]
  refine compensate_le (k,0) hr (begin_meas D k) (fun ω x => begin_set D ω k x) hF.meas ?_
  obtain ⟨S,hS,h⟩ := hF.inv
  filter_upwards [path_ae D hn,refreshed (k,0) ((path_ae D hn).and hS)] with ω hw hω
  filter_upwards [hω] with x hx
  filter_upwards [hω] with y hy hxy
  apply h _ _ _ hy.2 hx.2
  apply Prior.of_birth (k:=k) hy.1 hx.1
  · simp [arr_eq,begin_set,show setAt (k,0) ω y (k,0) = y by simp [setAt],
      (div_le_div_of_nonneg_right hxy.le hr.le)]
  · simp [arr_eq,begin_set,show setAt (k,0) ω x (k,0) = x by simp [setAt]]
  · intro m hm;rw [arr_set D ω y (.inr hm),arr_set D ω x (.inr hm)]
  · intro m hm;rw [kind_set D ω y (.inr hm.ne),kind_set D ω x (.inr hm.ne)]
  · intro m hm
    rw [dep_set D ω y (.inr hm) (.inr hm.ne) (.inr hm.ne),
        dep_set D ω x (.inr hm) (.inr hm.ne) (.inr hm.ne)]
  · intro m l hm; simp [setAt,Function.update_of_ne (show (m,l+3) ≠ (k,(0:ℕ)) by simp)]

lemma windows (h : Path D ω) (t : ℝ) (x : ℝ≥0∞) :
    (∑' k, if beginAt D ω k < t ∧ t ≤ arr D ω k then x else 0) =
      if 0 < t then x else 0 := by
  by_cases ht : 0 < t
  · have he := (h.grows.eventually (eventually_ge_atTop t)).exists
    let k := Nat.find he
    have hk : t ≤ arr D ω k := Nat.find_spec he
    have hb : beginAt D ω k < t := by
      cases eq : k with
      | zero => simpa [beginAt]
      | succ j =>
        change arr D ω j < t
        exact lt_of_not_ge (Nat.find_min he (show j < k by omega))
    rw [if_pos ht,tsum_eq_single k,if_pos ⟨hb,hk⟩]
    intro j hj
    apply if_neg
    rintro ⟨h1,h2⟩
    have hk' : k ≤ j := Nat.find_min' he h2
    cases j with
    | zero => omega
    | succ j =>
      change arr D ω j < t at h1
      exact h1.not_ge (hk.trans (h.strict.monotone (by omega)))
  rw [if_neg ht]
  refine (tsum_congr ?_).trans (tsum_zero (β:=ℕ) (α:=ℝ≥0∞))
  intro k
  apply if_neg;intro hk;exact ht (lt_of_le_of_lt (Finset.sum_nonneg fun j _ =>
    div_nonneg (h.pos (j,0)).le (Finset.sum_nonneg fun i _ => (D.positive i).le)) hk.1)

lemma Predict.at_arr {b : Bool} {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) : Measurable (fun ω => F (arr D ω k) ω) :=
  hF.meas.comp ((arr_meas D k).prodMk measurable_id)

lemma birth_all {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) :
    (∑' k, ∫⁻ ω, F (arr D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (total D) * ∫⁻ t, ∫⁻ ω, (if 0 < t then F t ω else 0) ∂seedLaw := by
  let f (k : ℕ) (t : ℝ) (ω : RandomSeeds) :=
    if beginAt D ω k < t ∧ t ≤ arr D ω k then F t ω else 0
  have hm (k : ℕ) : Measurable (Function.uncurry (f k)) := by
    exact Measurable.ite (by measurability) hF.meas measurable_const
  simp_rw [birth_comp hn hF]
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (μ:=volume)
    (f:=fun k t => ∫⁻ ω, f k t ω ∂seedLaw)
    (fun k => ((hm k).lintegral_prod_right).aemeasurable)]
  congr 1
  apply lintegral_congr
  intro t
  rw [←lintegral_tsum (f:=fun k => f k t) (fun k =>
    ((hm k).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [path_ae D hn] with ω hω
  exact windows hω _ _

lemma kind_factor (hn : 0 < n) (k : ℕ) (i : Fin n)
    {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt (k,1) ω u) = G ω) :
    (∫⁻ ω, (if kind D ω k = some i then G ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i / total D) * ∫⁻ ω, G ω ∂seedLaw := by
  let p := fun i => D.arrivalRate i / total D
  let P := fun u => categorical n p (Real.exp (-u)) = some i
  have mp : MeasurableSet {u|P u} :=
    measurableSet_eq_fun (show Measurable (fun u => categorical n p (Real.exp (-u))) by fun_prop)
      measurable_const
  have hr := total_pos D hn
  have hp : unitLaw {u|P u} = ENNReal.ofReal (D.arrivalRate i / total D) := by
    have hprob : (unitLaw {u|P u}).toReal = p i :=
      cat_prob (p:=p) (fun i => (div_pos (D.positive i) hr).le)
        (by unfold p; rw [←Finset.sum_div]; exact div_self hr.ne') i
    rw [show D.arrivalRate i / total D = _ from hprob.symm,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← hp]
  exact factor (k,1) hg h (P:=P) mp

lemma predict_mark {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (k : ℕ) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, F (arr D (setAt (k,1) ω u) k) (setAt (k,1) ω u) =
      F (arr D ω k) ω := by
  obtain ⟨S,hS,h⟩ := hF.inv
  filter_upwards [(path_ae D hn).and hS,refreshed (k,1) ((path_ae D hn).and hS)] with ω hω he
  filter_upwards [he] with u hu
  have eq := arr_set D ω (m:=k) (k:=k) (b:=1) u (.inl (by decide))
  rw [eq]
  exact h _ _ _ hu.2 hω.2 (Prior.change u hω.1 hu.1 le_rfl eq.ge (.inl (by decide)))

lemma birth_type {b : Bool} (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i) * ∫⁻ t, ∫⁻ ω, (if 0 < t then F t ω else 0) ∂seedLaw := by
  rw [lintegral_tsum (f:=fun k ω => if kind D ω k = some i then F (arr D ω k) ω else 0)
    (fun k => (Measurable.ite (measurableSet_eq_fun (kind_meas D k) measurable_const)
      (hF.at_arr k) measurable_const).aemeasurable)]
  refine (tsum_congr (fun k => kind_factor (D:=D) hn k i (hF.at_arr k) (predict_mark hn hF k))).trans ?_
  rw [ENNReal.tsum_mul_left,birth_all hn hF,←mul_assoc,←ENNReal.ofReal_mul
    (div_pos (D.positive i) (total_pos D hn)).le, div_mul_cancel₀ _ (total_pos D hn).ne']

lemma Prior.obs {q : ℝ} (h : Prior D false t ω η) (hq : q < t) :
    observation D q ω = observation D q η := by
  unfold observation
  congr 1
  · funext k
    by_cases e : arr D ω k < t ∨ arr D η k < t
    · rw [show arrivalTime _ _ _ = _ from (h.birth k e).1,show arrivalType _ _ _ = _ from (h.birth k e).2]
    push Not at e
    simp [show ¬arrivalTime D.toMarkedPoissonData ω k ≤ q from (hq.trans_le e.1).not_ge,
      show ¬arrivalTime D.toMarkedPoissonData η k ≤ q from (hq.trans_le e.2).not_ge]
  · congr 1
    · funext k
      by_cases e : dep D ω k < t ∨ dep D η k < t
      · rw [show departureTime _ _ _ = _ from h.leave k e]
      push Not at e
      simp [show ¬departureTime D ω k ≤ q from (hq.trans_le e.1).not_ge,
        show ¬departureTime D η k ≤ q from (hq.trans_le e.2).not_ge]
    · funext k; exact h.coins _ _ (.inl rfl)

def Earlier (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) (e : ℕ × ℕ) :=
  π e ω < ENNReal.ofReal t

def Fresh (π : MatchingPolicy) (ω : RandomSeeds) (t : ℝ) (k : ℕ) :=
  ∀ e, e.1 = k ∨ e.2 = k → ¬ Earlier π ω t e

def Adapt (D : Instance n) (b : Bool) (π : MatchingPolicy) : Prop :=
  ∃ S : Set RandomSeeds, (∀ᵐ ω ∂seedLaw, ω ∈ S) ∧
    ∀ t ω η, ω ∈ S → η ∈ S → Prior D b t ω η → ∀ e, Earlier π ω t e ↔ Earlier π η t e

lemma earlier_rat {π : MatchingPolicy} {e : ℕ × ℕ} :
    Earlier π ω t e ↔ ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) < t ∧ π e ω ≤ ENNReal.ofReal q := by
  constructor
  · intro h
    have hm := h.trans_le le_top
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (π e ω).toReal < t by
      exact (ENNReal.toReal_lt_of_lt_ofReal h))
    exact ⟨q,by exact_mod_cast (ENNReal.toReal_nonneg.trans hq.le),hq',
      (ENNReal.ofReal_toReal hm.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hq.le)⟩
  · rintro ⟨q,hq,hq',h⟩
    exact lt_of_le_of_lt h (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by exact_mod_cast hq) |>.mpr hq')

lemma adapt {π : MatchingPolicy} (h : admissible D π) : Adapt D false π := by
  let Q := {q : ℚ // 0 ≤ q}
  choose A hA hπ using fun e (q : Q) => h.2.1 e q.val (by exact_mod_cast q.property)
  let S := {ω | ∀ e (q : Q), ω ∈ A e q ↔ π e ω ≤ ENNReal.ofReal q.val}
  refine ⟨S,ae_all_iff.mpr fun e => ae_all_iff.mpr (hπ e),?_⟩
  intro t ω η hw he hp e
  rw [earlier_rat,earlier_rat]
  refine exists_congr fun q => and_congr_right fun hq => and_congr_right fun hq' => ?_
  let r : Q := ⟨q,hq⟩
  obtain ⟨U,hU,ha⟩ := hA e r
  rw [← hw e r,← he e r,←ha,Set.mem_preimage,Set.mem_preimage,hp.obs hq']
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω η : RandomSeeds} {t : ℝ}
  {π : MatchingPolicy} {b : Bool}

def Live (D : Instance n) (π : MatchingPolicy) (i : Fin n) (t : ℝ) (ω : RandomSeeds) (k : ℕ) :=
  kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k ∧ Fresh π ω t k

def liveCount (D : Instance n) (π : MatchingPolicy) (i : Fin n) (t : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if Live D π i t ω k then 1 else 0

def pop (D : Instance n) (π : MatchingPolicy) (t : ℝ) (ω : RandomSeeds) : State n :=
  fun i => ⌊(liveCount D π i t ω).toReal⌋₊
lemma Prior.live (hp : Prior D b t ω η)
    (hπ : ∀ e, Earlier π ω t e ↔ Earlier π η t e) (i : Fin n) (k : ℕ) :
    Live D π i t ω k ↔ Live D π i t η k := by
  have hd : t ≤ dep D ω k ↔ t ≤ dep D η k := by
    by_cases e : dep D ω k < t ∨ dep D η k < t
    · rw [hp.leave k e]
    push Not at e; exact iff_of_true e.1 e.2
  unfold Live Fresh;simp only [hd,hπ]
  by_cases e : arr D ω k < t ∨ arr D η k < t
  · rw [(hp.birth k e).1,(hp.birth k e).2]
  simp only [not_or] at e;simp [e.1,e.2]

lemma fresh_meas (h : admissible D π) (k : ℕ) :
    MeasurableSet {p : ℝ × RandomSeeds | Fresh π p.2 p.1 k} := by
  unfold Fresh Earlier
  have hm := h.1
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    (measurableSet_lt ((hm e).comp measurable_snd) (measurable_fst.ennreal_ofReal)).compl

lemma live_meas (h : admissible D π) (i : Fin n) (k : ℕ) :
    MeasurableSet {p : ℝ × RandomSeeds | Live D π i p.1 p.2 k} := by
  unfold Live
  exact (measurableSet_eq_fun ((kind_meas D k).comp measurable_snd) measurable_const).inter
    ((measurableSet_lt ((arr_meas D k).comp measurable_snd) measurable_fst).inter
      ((measurableSet_le measurable_fst ((dep_meas D k).comp measurable_snd)).inter (fresh_meas h k)))

lemma live_predict (h : admissible D π) (ha : Adapt D b π) (i : Fin n) :
    Predict D b (liveCount D π i) := by
  constructor
  · exact Measurable.ennreal_tsum (fun k => Measurable.ite (live_meas h i k)
      measurable_const measurable_const)
  obtain ⟨S,hS,hπ⟩ := ha
  refine ⟨S,hS,fun t ω η hw he hp => ?_⟩
  unfold liveCount;apply tsum_congr;intro k;simp only [hp.live (hπ t ω η hw he hp) i k]

lemma pop_predict (h : admissible D π) (ha : Adapt D b π) :
    Predict D b (pop D π) := by
  constructor
  · apply measurable_pi_iff.mpr;intro i
    exact (live_predict h ha i).meas.ennreal_toReal.nat_floor
  obtain ⟨S,hS,hπ⟩ := ha
  refine ⟨S,hS,fun t ω η hw he hp => ?_⟩
  funext i
  simp only [pop,liveCount,hp.live (hπ t ω η hw he hp) i]

lemma prior_dep {k : ℕ} (i : Fin n) (hm : 0 < μ D i) (x y : ℝ)
    (hxy : x < y) (ht : kind D ω k = some i) :
    Prior D b (arr D ω k + x / μ D i) (setAt (k,2) ω y) (setAt (k,2) ω x) := by
  constructor
  · intro m _
    rw [arr_set D ω y (.inl (by decide)),arr_set D ω x (.inl (by decide)),
      kind_set D ω y (.inl (by decide)),kind_set D ω x (.inl (by decide))]
    exact ⟨rfl,rfl⟩
  · intro m h
    by_cases e : m=k
    · subst m
      have he (z : ℝ) : dep D (setAt (k,2) ω z) k = arr D ω k + z / μ D i := by
        rw [dep_eq ((kind_set D ω z (.inl (by decide))).trans ht),
          arr_set D ω z (.inl (by decide)),show setAt (k,2) ω z (k,2) = z by simp [setAt]]
      rw [he,he] at h
      simp [(div_lt_div_of_pos_right hxy hm).not_gt] at h
    rw [dep_set D ω y (.inl (by decide)) (.inl (by decide)) (.inr e),
        dep_set D ω x (.inl (by decide)) (.inl (by decide)) (.inr e)]
  · intro m l _
    simp [setAt,Function.update_of_ne (show (m,l+3) ≠ (k,(2:ℕ)) by simp)]

lemma death_one (i : Fin n) (k : ℕ)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F)
    (hz : ∀ t ω, F t ω ≠ 0 → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    (∫⁻ ω, F (dep D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ t, ∫⁻ ω, F t ω ∂seedLaw := by
  by_cases hm : 0 < μ D i
  case neg =>
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hm), zero_mul]
    refine (lintegral_congr_ae ?_).trans (lintegral_zero)
    exact Eventually.of_forall fun ω => by
      by_contra h
      obtain ⟨h1,h2,_⟩ := hz _ _ h
      exact (dep_dichotomy h1).elim h2.ne.symm hm
  let G (t : ℝ) (ω : RandomSeeds) := if kind D ω k = some i then F t ω else 0
  have mg : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_eq_fun ((kind_meas D k).comp measurable_snd) measurable_const)
      hF.meas measurable_const
  have hp : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      G (arr D ω k + x / μ D i) (setAt (k,2) ω y) =
      G (arr D ω k + x / μ D i) (setAt (k,2) ω x) := by
    obtain ⟨S,hS,h⟩ := hF.inv
    filter_upwards [refreshed (k,2) hS] with ω hw
    filter_upwards [hw] with x hx
    filter_upwards [hw] with y hy hxy
    unfold G
    rw [kind_set D ω y (.inl (by decide)),kind_set D ω x (.inl (by decide))]
    split
    · rename_i he
      exact h _ _ _ hy hx (prior_dep i hm x y hxy he)
    · rfl
  have h := compensate_le (k,2) hm (arr_meas D k) (fun ω x => arr_set D ω x
    (.inl (by decide))) mg hp
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr;intro ω
    unfold G;split
    · rename_i he;rw [dep_eq he]
    · rename_i he;by_contra h;exact he (hz _ _ h).1
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases he : kind D ω k = some i
  · by_cases hc : arr D ω k < t ∧ t ≤ arr D ω k + ω (k,2) / μ D i
    · simp [hc,G,he]
    · rw [if_neg hc];symm;by_contra h
      exact hc (by simpa [dep_eq he] using (hz _ _ h).2)
  · have hs : F t ω = 0 := by by_contra h;exact he (hz _ _ h).1
    simp [G,he,hs]

lemma death_all (i : Fin n) {F : ℕ → ℝ → RandomSeeds → ℝ≥0∞}
    (hF : ∀ k, Predict D b (F k))
    (hz : ∀ k t ω, F k t ω ≠ 0 → kind D ω k = some i ∧ arr D ω k < t ∧ t ≤ dep D ω k) :
    (∫⁻ ω, ∑' k, F k (dep D ω k) ω ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ t, ∫⁻ ω, ∑' k, F k t ω ∂seedLaw := by
  rw [lintegral_tsum (f:=fun k ω => F k (dep D ω k) ω)
    (fun k => ((hF k).meas.comp ((dep_meas D k).prodMk measurable_id)).aemeasurable)]
  refine (tsum_congr (fun k => death_one i k (hF k) (hz k))).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (f:=fun k t => ∫⁻ ω, F k t ω ∂seedLaw)
    (fun k => ((hF k).meas.lintegral_prod_right).aemeasurable)]
  congr 1;apply lintegral_congr;intro t
  exact (lintegral_tsum (f:=fun k => F k t)
    (fun k => ((hF k).meas.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
lemma Predict.restrict {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F) (T : ℝ) :
    Predict D b (fun t ω => if t ∈ Set.Ioc 0 T then F t ω else 0) := by
  constructor
  · exact Measurable.ite (measurableSet_Ioc.preimage measurable_fst) hF.meas measurable_const
  obtain ⟨S,hS,h⟩ := hF.inv
  exact ⟨S,hS,fun t ω η hw he hp => by rw [h t ω η hw he hp]⟩

lemma Predict.const (D : Instance n) (b : Bool) (c : ℝ≥0∞) :
    Predict D b (fun _ _ => c) :=
  ⟨measurable_const,Set.univ,Eventually.of_forall (fun _ => trivial),by intros;rfl⟩

lemma Predict.live {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F)
    (h : admissible D π) (ha : Adapt D b π) (i : Fin n) (k : ℕ) :
    Predict D b (fun t ω => if Live D π i t ω k then F t ω else 0) := by
  constructor
  · exact Measurable.ite (live_meas h i k) hF.meas measurable_const
  obtain ⟨S,hS,h1⟩ := hF.inv
  obtain ⟨U,hU,h2⟩ := ha
  refine ⟨S∩U,hS.and hU,fun t ω η hw he hp => ?_⟩
  simp only [h1 t ω η hw.1 he.1 hp, hp.live (h2 t ω η hw.2 he.2 hp) i k]

def span (T : ℝ) := ((volume : Measure ℝ).restrict (Set.Ioc 0 T)).prod seedLaw
instance span_fin (T : ℝ) : IsFiniteMeasure (span T) := by unfold span; infer_instance

lemma span_total (T : ℝ) : span T Set.univ = ENNReal.ofReal T := by
  unfold span;rw [←Set.univ_prod_univ,Measure.prod_prod];simp

lemma span_apply {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (T : ℝ) :
    (∫⁻ t, ∫⁻ ω, (if t ∈ Set.Ioc 0 T then F t ω else 0) ∂seedLaw) =
      ∫⁻ p, F p.1 p.2 ∂span T := by
  unfold span
  refine Eq.trans ?_ (lintegral_prod _ hF.aemeasurable).symm
  rw [←lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr;intro t
  by_cases ht : t ∈ Set.Ioc 0 T <;> simp [Set.indicator,ht]

lemma span_birth (hn : 0 < n) {F : ℝ → RandomSeeds → ℝ≥0∞}
    (hF : Predict D b F) (T : ℝ) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if kind D ω k = some i ∧ arr D ω k ≤ T then F (arr D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (D.arrivalRate i) * ∫⁻ p, F p.1 p.2 ∂span T := by
  refine Eq.trans ?_ ((birth_type hn (hF.restrict T) i).trans ?_)
  · apply lintegral_congr_ae;filter_upwards [path_ae D hn] with ω hω
    apply tsum_congr;intro k;simp [Set.mem_Ioc,hω.birth,ite_and]
  rw [←span_apply hF.meas T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : 0 < t <;> simp [Set.mem_Ioc,ht]

lemma span_death (h : admissible D π) (ha : Adapt D b π)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hF : Predict D b F) (T : ℝ) (i : Fin n) :
    (∫⁻ ω, ∑' k, (if Live D π i (dep D ω k) ω k ∧ dep D ω k ≤ T
        then F (dep D ω k) ω else 0) ∂seedLaw) =
      ENNReal.ofReal (μ D i) * ∫⁻ p, liveCount D π i p.1 p.2 * F p.1 p.2 ∂span T := by
  have mF : Measurable (Function.uncurry fun t ω => liveCount D π i t ω * F t ω) :=
    (live_predict h ha i).meas.mul hF.meas
  refine Eq.trans ?_ ((death_all i (fun k => (hF.restrict T).live h ha i k) ?_).trans ?_)
  · apply lintegral_congr_ae
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    filter_upwards [path_ae D hn] with ω hw
    apply tsum_congr;intro k
    simp [Set.mem_Ioc, (hw.birth k).trans_le (dep_ge D hw.pos k),ite_and]
  · intro k t ω ht
    by_cases e : Live D π i t ω k
    · exact ⟨e.1,e.2.1,e.2.2.1⟩
    simp [e] at ht
  rw [←span_apply mF T]
  congr 1;apply lintegral_congr;intro t;apply lintegral_congr;intro ω
  by_cases ht : t ∈ Set.Ioc 0 T
  · simp only [if_pos ht,liveCount,←ENNReal.tsum_mul_right,ite_mul,one_mul,zero_mul]
  simp [ht]

def births (D : Instance n) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' k, if arr D ω k ≤ T then 1 else 0

@[fun_prop] lemma births_meas (D : Instance n) (T : ℝ) : Measurable (births D T) :=
  Measurable.ennreal_tsum fun k => Measurable.ite
    (measurableSet_le (arr_meas D k) measurable_const) measurable_const measurable_const

lemma exp_births (D : Instance n) (hn : 0 < n) (T : ℝ) :
    (∫⁻ ω, births D T ω ∂seedLaw) = ENNReal.ofReal (total D) * ENNReal.ofReal T := by
  have hf := Predict.const D false 1
  refine Eq.trans ?_ ((birth_all hn (hf.restrict T)).trans ?_)
  · refine Eq.trans ?_ (lintegral_tsum (f:=fun k ω =>
      if arr D ω k ∈ Set.Ioc 0 T then (1:ℝ≥0∞) else 0)
      (fun k => ((hf.restrict T).at_arr k).aemeasurable))
    apply lintegral_congr_ae;filter_upwards [path_ae D hn] with ω hω
    unfold births; apply tsum_congr;intro k;simp [Set.mem_Ioc,hω.birth]
  congr 1
  refine Eq.trans ?_ ((span_apply hf.meas T).trans ?_)
  · apply lintegral_congr;intro t;apply lintegral_congr;intro ω
    by_cases ht : 0 < t <;> simp [Set.mem_Ioc,ht]
  simp [span_total]

def born (D : Instance n) (T : ℝ) (ω : RandomSeeds) :=
  Finset.range (arrivalCutoff D ω T)

lemma Path.mem_born (h : Path D ω) {k : ℕ} : k ∈ born D t ω ↔ arr D ω k ≤ t := by
  have he := (h.grows.eventually (eventually_gt_atTop t)).exists
  unfold born arrivalCutoff
  rw [dif_pos he,Finset.mem_range]
  exact ⟨fun hk => not_lt.mp (Nat.find_min he hk),fun ha =>
    h.strict.lt_iff_lt.mp (ha.trans_lt (Nat.find_spec he))⟩

lemma Path.births_eq (h : Path D ω) (T : ℝ) : births D T ω = (born D T ω).card := by
  unfold births
  rw [tsum_eq_sum (s:=born D T ω) (fun k hk => if_neg (mt h.mem_born.mpr hk))]
  simp [Finset.sum_ite_of_true (s:=born D T ω) (p:=fun k => arr D ω k ≤ T)
    (fun _ hk => h.mem_born.mp hk)]
end
end DynCore
end

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
open DynStochMatching.Reward StationaryBipMatching

namespace OFFRelax
open DynCore

set_option autoImplicit false
set_option linter.all false

variable {m k : ℕ}

/-- Number of offline type-`i` arrivals by time `t`. -/
noncomputable def A (M : Market m k) (i : Fin m) (t : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' l : ℕ, if arrivalType M.toInstance.toMarkedPoissonData ω l = some (Fin.castAdd k i) ∧
    arrivalTime M.toInstance.toMarkedPoissonData ω l ≤ t then 1 else 0

/-- Number of type-`j` online arrivals by time `T` that find an `H`-type offline node present. -/
noncomputable def Opp (M : Market m k) (j : Fin k) (H : Finset (Fin m)) (T : ℝ) (ω : RandomSeeds) : ℝ≥0∞ :=
  ∑' b : ℕ,
      let t := arrivalTime M.toInstance.toMarkedPoissonData ω b
      if arrivalType M.toInstance.toMarkedPoissonData ω b = some (Fin.natAdd m j) ∧ t ≤ T ∧
        (∃ (a : ℕ) (i : Fin m), i ∈ H ∧
        arrivalType M.toInstance.toMarkedPoissonData ω a = some (Fin.castAdd k i) ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω a < t ∧ t ≤ departureTime M.toInstance ω a) then (1 : ℝ≥0∞) else 0

lemma A_meas (M : Market m k) (i : Fin m) (t : ℝ) : Measurable (A M i t) := by
  unfold A
  refine Measurable.ennreal_tsum fun l => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_eq_fun (kind_meas M.toInstance l) measurable_const).inter
    (measurableSet_le (arr_meas M.toInstance l) measurable_const)

lemma Opp_meas (M : Market m k) (j : Fin k) (H : Finset (Fin m)) (T : ℝ) : Measurable (Opp M j H T) := by
  unfold Opp
  refine Measurable.ennreal_tsum fun b => Measurable.ite ?_ measurable_const measurable_const
  refine (measurableSet_eq_fun (kind_meas M.toInstance b) measurable_const).inter
    ((measurableSet_le (arr_meas M.toInstance b) measurable_const).inter ?_)
  have e : {ω : RandomSeeds | ∃ (a : ℕ) (i : Fin m), i ∈ H ∧
        arrivalType M.toInstance.toMarkedPoissonData ω a = some (Fin.castAdd k i) ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω a < arrivalTime M.toInstance.toMarkedPoissonData ω b ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω b ≤ departureTime M.toInstance ω a} =
      ⋃ a : ℕ, ⋃ i : Fin m, ({ω | i ∈ H} ∩ ({ω | arrivalType M.toInstance.toMarkedPoissonData ω a = some (Fin.castAdd k i)} ∩
        ({ω | arrivalTime M.toInstance.toMarkedPoissonData ω a < arrivalTime M.toInstance.toMarkedPoissonData ω b} ∩
        {ω | arrivalTime M.toInstance.toMarkedPoissonData ω b ≤ departureTime M.toInstance ω a}))) := by
    ext ω; simp
  change MeasurableSet {ω : RandomSeeds | ∃ (a : ℕ) (i : Fin m), i ∈ H ∧
        arrivalType M.toInstance.toMarkedPoissonData ω a = some (Fin.castAdd k i) ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω a < arrivalTime M.toInstance.toMarkedPoissonData ω b ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω b ≤ departureTime M.toInstance ω a}
  rw [e]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun i => ?_
  refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter
    (measurableSet_eq_fun (kind_meas M.toInstance a) measurable_const)
    (MeasurableSet.inter (measurableSet_lt (arr_meas M.toInstance a) (arr_meas M.toInstance b))
      (measurableSet_le (arr_meas M.toInstance b) (dep_meas M.toInstance a))))

lemma split_type (α : Fin (m + k)) : (∃ i, α = Fin.castAdd k i) ∨ (∃ j, α = Fin.natAdd m j) :=
  Fin.addCases (motive := fun α => (∃ i, α = Fin.castAdd k i) ∨ (∃ j, α = Fin.natAdd m j))
    (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) α

lemma life_off (M : Market m k) (i : Fin m) :
    M.toInstance.lifetime (Fin.castAdd k i) = Lifetime.exponential (M.patience i) (M.patience_pos i) := by
  simp [Market.toInstance, Market.lifetimes]

lemma life_on (M : Market m k) (j : Fin k) :
    M.toInstance.lifetime (Fin.natAdd m j) = Lifetime.immediate := by
  simp [Market.toInstance, Market.lifetimes]

lemma rew_oo (M : Market m k) (i i' : Fin m) :
    M.toInstance.reward (Fin.castAdd k i) (Fin.castAdd k i') = 0 := by
  simp [Market.toInstance, Market.pairRewardFn]
lemma rew_nn (M : Market m k) (j j' : Fin k) :
    M.toInstance.reward (Fin.natAdd m j) (Fin.natAdd m j') = 0 := by
  simp [Market.toInstance, Market.pairRewardFn]
lemma rew_on (M : Market m k) (i : Fin m) (j : Fin k) :
    M.toInstance.reward (Fin.castAdd k i) (Fin.natAdd m j) = M.reward i j := by
  simp [Market.toInstance, Market.pairRewardFn]

/-- An online node present at `τ` arrived exactly at `τ`. -/
lemma online_present (M : Market m k) {ω : RandomSeeds} {τ : ℝ} {q : ℕ} {j : Fin k}
    (hk : arrivalType M.toInstance.toMarkedPoissonData ω q = some (Fin.natAdd m j))
    (hp : present M.toInstance ω τ q) : τ = arrivalTime M.toInstance.toMarkedPoissonData ω q := by
  obtain ⟨_, harr, α, hα, hd⟩ := hp
  rw [hk] at hα; cases hα
  rcases hd with hd | hd
  · exfalso
    have : departureTime M.toInstance ω q = arrivalTime M.toInstance.toMarkedPoissonData ω q := by
      simp [departureTime, hk, life_on, lifetimeDuration]
    linarith
  · exact hd.2

/-- An offline node present at `τ` has not yet departed. -/
lemma offline_present (M : Market m k) {ω : RandomSeeds} {τ : ℝ} {l : ℕ} {i : Fin m}
    (hk : arrivalType M.toInstance.toMarkedPoissonData ω l = some (Fin.castAdd k i))
    (hp : present M.toInstance ω τ l) :
    arrivalTime M.toInstance.toMarkedPoissonData ω l ≤ τ ∧ τ < departureTime M.toInstance ω l := by
  obtain ⟨_, harr, α, hα, hd⟩ := hp
  rw [hk] at hα; cases hα
  refine ⟨harr, ?_⟩
  rcases hd with hd | hd
  · exact hd
  · exfalso; rw [life_off] at hd; exact Lifetime.noConfusion hd.1

lemma tsum_fst_le (S : Set (ℕ × ℕ)) [DecidablePred (· ∈ S)] (hS : Set.InjOn Prod.fst S) (g : ℕ → ℝ≥0∞) :
    ∑' e : ℕ × ℕ, (if e ∈ S then g e.1 else 0) ≤ ∑' l, g l := by
  have h1 : ∑' e : ℕ × ℕ, (if e ∈ S then g e.1 else 0) = ∑' e : S, g e.1.1 := by
    rw [tsum_subtype S (fun e => g e.1)]
    apply tsum_congr; intro e; simp [Set.indicator]
  rw [h1]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun e : S => e.1.1)
    (fun a b h => Subtype.ext (hS a.2 b.2 h)) g

lemma tsum_snd_le (S : Set (ℕ × ℕ)) [DecidablePred (· ∈ S)] (hS : Set.InjOn Prod.snd S) (g : ℕ → ℝ≥0∞) :
    ∑' e : ℕ × ℕ, (if e ∈ S then g e.2 else 0) ≤ ∑' l, g l := by
  have h1 : ∑' e : ℕ × ℕ, (if e ∈ S then g e.2 else 0) = ∑' e : S, g e.1.2 := by
    rw [tsum_subtype S (fun e => g e.2)]
    apply tsum_congr; intro e; simp [Set.indicator]
  rw [h1]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun e : S => e.1.2)
    (fun a b h => Subtype.ext (hS a.2 b.2 h)) g

/-- The clairvoyant reward on one path is bounded by the dual certificate applied to the counts. -/
lemma path_bound (M : Market m k) (a : Fin m → ℝ) (b : Fin k → Finset (Fin m) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j H, 0 ≤ b j H)
    (hr : ∀ i j, M.reward i j ≤ a i + ∑ H : Finset (Fin m), if i ∈ H then b j H else 0)
    {ω : RandomSeeds} (hω : 0 < m + k → Path M.toInstance ω) {t : ℝ} (ht : 0 ≤ t)
    (π : MatchingPolicy) (hf : feasiblePath M.toInstance π ω) :
    accumulatedRewardPart M.toInstance π true t ω ≤
      ∑ i, ENNReal.ofReal (a i) * A M i t ω + ∑ j, ∑ H, ENNReal.ofReal (b j H) * Opp M j H t ω := by
  set S : Set (ℕ × ℕ) := {e | e.1 < e.2 ∧ π e ω ≠ ⊤ ∧ π e ω ≤ ENNReal.ofReal t} with hSdef
  have injS1 : Set.InjOn Prod.fst S := fun e he f hf' h =>
    hf.2 e f he.2.1 hf'.2.1 (Or.inl h)
  have injS2 : Set.InjOn Prod.snd S := fun e he f hf' h =>
    hf.2 e f he.2.1 hf'.2.1 (Or.inr (Or.inr (Or.inr h)))
  let u : Fin m → ℕ → ℝ≥0∞ := fun i l =>
    if arrivalType M.toInstance.toMarkedPoissonData ω l = some (Fin.castAdd k i) ∧
      arrivalTime M.toInstance.toMarkedPoissonData ω l ≤ t then 1 else 0
  let v : Fin k → Finset (Fin m) → ℕ → ℝ≥0∞ := fun j H b' =>
      let t' := arrivalTime M.toInstance.toMarkedPoissonData ω b'
      if arrivalType M.toInstance.toMarkedPoissonData ω b' = some (Fin.natAdd m j) ∧ t' ≤ t ∧
        (∃ (a : ℕ) (i : Fin m), i ∈ H ∧
        arrivalType M.toInstance.toMarkedPoissonData ω a = some (Fin.castAdd k i) ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω a < t' ∧ t' ≤ departureTime M.toInstance ω a) then (1 : ℝ≥0∞) else 0
  -- termwise bound
  have term : ∀ e : ℕ × ℕ, (if e.1 < e.2 ∧ π e ω ≠ ⊤ ∧ π e ω ≤ ENNReal.ofReal t then
      ENNReal.ofReal (pairReward M.toInstance ω e) else 0) ≤
      ∑ i, ENNReal.ofReal (a i) * (if e ∈ S then u i e.1 else 0) +
        ∑ j, ∑ H, ENNReal.ofReal (b j H) * (if e ∈ S then v j H e.2 else 0) := by
    intro e
    by_cases hc : e.1 < e.2 ∧ π e ω ≠ ⊤ ∧ π e ω ≤ ENNReal.ofReal t
    swap; · rw [if_neg hc]; exact bot_le
    rw [if_pos hc]
    have heS : e ∈ S := hc
    simp only [heS, if_true]
    obtain ⟨hlt, hp1, hp2⟩ := hf.1 e hc.2.1
    have hτ : (π e ω).toReal ≤ t := ENNReal.toReal_le_of_le_ofReal ht hc.2.2
    -- types
    obtain ⟨_, _, α, hα, _⟩ := hp1
    obtain ⟨_, _, β, hβ, _⟩ := hp2
    have hn : 0 < m + k := Nat.zero_lt_of_lt α.isLt
    have hP := hω hn
    have hrew : pairReward M.toInstance ω e = M.toInstance.reward α β := by
      simp [pairReward, hα, hβ]
    rw [hrew]
    rcases split_type α with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases split_type β with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · rw [rew_oo]; simp
    · -- offline e.1 of type i, online e.2 of type j'
      rw [rew_on]
      have hq := online_present M hβ (hf.1 e hc.2.1).2.2
      have hl := offline_present M hα (hf.1 e hc.2.1).2.1
      have hstrict : arrivalTime M.toInstance.toMarkedPoissonData ω e.1 <
          arrivalTime M.toInstance.toMarkedPoissonData ω e.2 := hP.strict hlt
      have hu1 : u i e.1 = 1 := by
        simp only [u]; rw [if_pos ⟨hα, hl.1.trans hτ⟩]
      have hv1 : ∀ H, i ∈ H → v j' H e.2 = 1 := by
        intro H hH
        simp only [v]
        rw [if_pos ⟨hβ, hq ▸ hτ, e.1, i, hH, hα, hstrict, by rw [← hq]; exact hl.2.le⟩]
      have hsum : ENNReal.ofReal (M.reward i j') ≤ ENNReal.ofReal (a i) +
          ∑ H : Finset (Fin m), ENNReal.ofReal (if i ∈ H then b j' H else 0) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun H _ => by split_ifs <;> simp [hb]),
          ← ENNReal.ofReal_add (ha i) (Finset.sum_nonneg fun H _ => by split_ifs <;> simp [hb])]
        exact ENNReal.ofReal_le_ofReal (hr i j')
      refine hsum.trans (add_le_add ?_ ?_)
      · calc ENNReal.ofReal (a i) = ENNReal.ofReal (a i) * u i e.1 := by rw [hu1, mul_one]
          _ ≤ ∑ i'', ENNReal.ofReal (a i'') * u i'' e.1 :=
            Finset.single_le_sum (f := fun i'' => ENNReal.ofReal (a i'') * u i'' e.1)
              (fun _ _ => bot_le) (Finset.mem_univ i)
      · calc ∑ H : Finset (Fin m), ENNReal.ofReal (if i ∈ H then b j' H else 0)
            ≤ ∑ H, ENNReal.ofReal (b j' H) * v j' H e.2 := by
              apply Finset.sum_le_sum; intro H _
              by_cases hH : i ∈ H
              · rw [if_pos hH, hv1 H hH, mul_one]
              · rw [if_neg hH]; simp
          _ ≤ ∑ j'', ∑ H, ENNReal.ofReal (b j'' H) * v j'' H e.2 :=
            Finset.single_le_sum (f := fun j'' => ∑ H, ENNReal.ofReal (b j'' H) * v j'' H e.2)
              (fun _ _ => bot_le) (Finset.mem_univ j')
    · -- online e.1, offline e.2: impossible
      exfalso
      have hq := online_present M hα (hf.1 e hc.2.1).2.1
      have hl := offline_present M hβ (hf.1 e hc.2.1).2.2
      have hstrict := hP.strict hlt
      linarith [hl.1]
    · rw [rew_nn]; simp
  -- sum up
  calc accumulatedRewardPart M.toInstance π true t ω
      = ∑' e : ℕ × ℕ, (if e.1 < e.2 ∧ π e ω ≠ ⊤ ∧ π e ω ≤ ENNReal.ofReal t then
          ENNReal.ofReal (pairReward M.toInstance ω e) else 0) := by
        simp [accumulatedRewardPart]
    _ ≤ ∑' e : ℕ × ℕ, (∑ i, ENNReal.ofReal (a i) * (if e ∈ S then u i e.1 else 0) +
        ∑ j, ∑ H, ENNReal.ofReal (b j H) * (if e ∈ S then v j H e.2 else 0)) := ENNReal.tsum_le_tsum term
    _ = ∑ i, ENNReal.ofReal (a i) * ∑' e : ℕ × ℕ, (if e ∈ S then u i e.1 else 0) +
        ∑ j, ∑ H, ENNReal.ofReal (b j H) * ∑' e : ℕ × ℕ, (if e ∈ S then v j H e.2 else 0) := by
        rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
          Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 1
        · apply Finset.sum_congr rfl; intro i _; rw [ENNReal.tsum_mul_left]
        · apply Finset.sum_congr rfl; intro j _
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          apply Finset.sum_congr rfl; intro H _; rw [ENNReal.tsum_mul_left]
    _ ≤ ∑ i, ENNReal.ofReal (a i) * A M i t ω + ∑ j, ∑ H, ENNReal.ofReal (b j H) * Opp M j H t ω := by
        gcongr with i _ j _ H _
        · exact tsum_fst_le S injS1 (u i)
        · exact tsum_snd_le S injS2 (v j H)

lemma exp_A (M : Market m k) (i : Fin m) (t : ℝ) :
    ∫⁻ ω, A M i t ω ∂seedLaw = ENNReal.ofReal (M.offRate i) * ENNReal.ofReal t := by
  have hn : 0 < m + k := Nat.zero_lt_of_lt (Fin.castAdd k i).isLt
  have h := span_birth (D := M.toInstance) hn (Predict.const M.toInstance false 1) t (Fin.castAdd k i)
  have hr : M.toInstance.arrivalRate (Fin.castAdd k i) = M.offRate i := by
    simp [Market.toInstance, Market.allRates]
  simp only [lintegral_const, span_total, one_mul] at h
  rw [hr] at h
  unfold A
  convert h using 1

theorem main (M : Market m k) : M.optOff ≤ M.tlpOffValue := by
  obtain ⟨x, a, b, hx, ha, hb, hr, hval⟩ := offline_dual_certificate M
  have hle : (M.lpGain x : EReal) ≤ M.tlpOffValue :=
    le_iSup (fun y : {x : LPSol m k // M.offFeasible x} => (M.lpGain y.val : EReal)) ⟨x, hx⟩
  refine le_trans ?_ hle
  have hw : ∀ (H : Finset (Fin m)) , 0 ≤ 1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i)) := by
    intro H
    have : 0 ≤ ∑ i ∈ H, M.offRate i / M.patience i :=
      Finset.sum_nonneg fun i _ => (div_pos (M.offRate_pos i) (M.patience_pos i)).le
    have : Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hL : 0 ≤ M.lpGain x := by
    rw [hval]
    refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (M.offRate_pos i).le (ha i))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun H _ =>
        mul_nonneg (mul_nonneg (M.onRate_pos j).le (hw H)) (hb j H))
  -- expectation bound for t ≥ 0
  have key : ∀ t : ℝ, 0 ≤ t → ∫⁻ ω, M.offlineReward t ω ∂seedLaw ≤ ENNReal.ofReal (t * M.lpGain x) := by
    intro t ht
    have hpath : ∀ᵐ ω ∂seedLaw, 0 < m + k → Path M.toInstance ω := by
      by_cases hn : 0 < m + k
      · filter_upwards [path_ae M.toInstance hn] with ω hω using fun _ => hω
      · exact Eventually.of_forall fun ω h => absurd h hn
    calc ∫⁻ ω, M.offlineReward t ω ∂seedLaw
        ≤ ∫⁻ ω, (∑ i, ENNReal.ofReal (a i) * A M i t ω + ∑ j, ∑ H, ENNReal.ofReal (b j H) * Opp M j H t ω) ∂seedLaw := by
          apply lintegral_mono_ae
          filter_upwards [hpath] with ω hω
          unfold Market.offlineReward
          exact iSup₂_le fun π hf => path_bound M a b ha hb hr hω ht π hf
      _ = ∑ i, ENNReal.ofReal (a i) * ∫⁻ ω, A M i t ω ∂seedLaw +
            ∑ j, ∑ H, ENNReal.ofReal (b j H) * ∫⁻ ω, Opp M j H t ω ∂seedLaw := by
          rw [lintegral_add_left (Finset.measurable_sum _ fun i _ => (A_meas M i t).const_mul _),
            lintegral_finset_sum _ fun i _ => (A_meas M i t).const_mul _,
            lintegral_finset_sum _ fun j _ => Finset.measurable_sum _ fun H _ => (Opp_meas M j H t).const_mul _]
          congr 1
          · apply Finset.sum_congr rfl; intro i _; rw [lintegral_const_mul _ (A_meas M i t)]
          · apply Finset.sum_congr rfl; intro j _
            rw [lintegral_finset_sum _ fun H _ => (Opp_meas M j H t).const_mul _]
            apply Finset.sum_congr rfl; intro H _; rw [lintegral_const_mul _ (Opp_meas M j H t)]
      _ ≤ ∑ i, ENNReal.ofReal (a i) * (ENNReal.ofReal (M.offRate i) * ENNReal.ofReal t) +
            ∑ j, ∑ H, ENNReal.ofReal (b j H) * (ENNReal.ofReal (M.onRate j) * ENNReal.ofReal t *
              ENNReal.ofReal (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i)))) := by
          gcongr with i _ j _ H _
          · rw [exp_A]
          · exact subset_arrival_opportunities M H t j
      _ = ENNReal.ofReal (t * M.lpGain x) := by
          rw [hval, mul_add, Finset.mul_sum, Finset.mul_sum,
            ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => mul_nonneg ht (mul_nonneg (M.offRate_pos i).le (ha i)))
              (Finset.sum_nonneg fun j _ => mul_nonneg ht (Finset.sum_nonneg fun H _ =>
                mul_nonneg (mul_nonneg (M.onRate_pos j).le (hw H)) (hb j H))),
            ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht (mul_nonneg (M.offRate_pos i).le (ha i))),
            ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg ht (Finset.sum_nonneg fun H _ =>
                mul_nonneg (mul_nonneg (M.onRate_pos j).le (hw H)) (hb j H)))]
          congr 1
          · apply Finset.sum_congr rfl; intro i _
            rw [← ENNReal.ofReal_mul (M.offRate_pos i).le, ← ENNReal.ofReal_mul (ha i)]
            congr 1; ring
          · apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun H _ => mul_nonneg ht
                (mul_nonneg (mul_nonneg (M.onRate_pos j).le (hw H)) (hb j H)))]
            apply Finset.sum_congr rfl; intro H _
            rw [← ENNReal.ofReal_mul (M.onRate_pos j).le, ← ENNReal.ofReal_mul (mul_nonneg (M.onRate_pos j).le ht),
              ← ENNReal.ofReal_mul (hb j H)]
            congr 1; ring
  -- pass to the liminf
  unfold Market.optOff
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hk := key t ht.le
  have hfin : ∫⁻ ω, M.offlineReward t ω ∂seedLaw ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have h2 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg ht.le hL) hk
  calc t⁻¹ * (∫⁻ ω, M.offlineReward t ω ∂seedLaw).toReal ≤ t⁻¹ * (t * M.lpGain x) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)
    _ = M.lpGain x := by field_simp

end OFFRelax

theorem solution {m k : ℕ} (M : StationaryBipMatching.Market m k) : M.optOff ≤ M.tlpOffValue :=
  OFFRelax.main M
