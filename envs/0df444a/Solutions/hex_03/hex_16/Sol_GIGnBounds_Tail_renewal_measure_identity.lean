-- Prove2me | solution 1 for GIGnBounds.Tail.renewal_measure_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:11:15.477377+00:00
-- url     : https://prove2.me/submissions/6d734dba-1e6f-46f6-a5f3-08b69ec51adc

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail
namespace RenAux

lemma diverge (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ N, ∃ j ≥ N, ε ≤ a j) (T t : ℝ) :
    {k : ℕ | T + ∑ j ∈ Finset.range k, a j ≤ t}.Finite := by
  have mono : ∀ k k', k ≤ k' → ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k', a j :=
    fun k k' h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
      (fun i _ _ => ha i)
  have key : ∀ M : ℕ, ∃ K, ∀ k ≥ K, (M : ℝ) * ε ≤ ∑ j ∈ Finset.range k, a j := by
    intro M
    induction M with
    | zero => exact ⟨0, fun k _ => by simpa using Finset.sum_nonneg (fun i _ => ha i)⟩
    | succ M ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨j, hj, hεj⟩ := hinf K
      refine ⟨j + 1, fun k hk => ?_⟩
      have h1 := hK j hj
      have h2 := mono (j + 1) k hk
      rw [Finset.sum_range_succ] at h2
      push_cast; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((t - T) / ε)
  obtain ⟨K, hK⟩ := key M
  apply (Finset.finite_toSet (Finset.range K)).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  have := hK k (not_lt.mp hcon)
  rw [div_lt_iff₀ hε] at hM
  linarith

lemma exists_eps (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsTimeLaw μ) :
    ∃ ε > 0, 0 < μ (Set.Ici ε) := by
  by_contra hc
  push Not at hc
  have hnull : μ {x : ℝ | ¬ x ≤ 0} = 0 := by
    apply measure_mono_null (t := ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)))
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    · exact measure_iUnion_null (fun n => le_antisymm (hc _ (by positivity)) bot_le)
  have hae : (fun x : ℝ => x) ≤ᵐ[μ] 0 := by
    rw [Filter.EventuallyLE, ae_iff]; simpa using hnull
  have := integral_nonpos_of_ae hae
  linarith [h.mean_pos]



lemma rate_nonneg {μS : Measure ℝ} (hS : IsTimeLaw μS) : 0 ≤ rate μS := by
  unfold rate mean; exact inv_nonneg.mpr hS.mean_pos.le

lemma lintegral_eqLaw {μS : Measure ℝ} [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ r, f r ∂(eqLaw μS) = ENNReal.ofReal (rate μS) * ∫⁻ x, (∫⁻ r in Set.Ioc 0 x, f r) ∂μS := by
  have hdm : Measurable (fun z : ℝ => μS (Set.Ioi z)) := by
    apply Antitone.measurable
    intro a b hab; exact measure_mono (Set.Ioi_subset_Ioi hab)
  have hden : (fun z => ENNReal.ofReal (rate μS * (μS (Set.Ioi z)).toReal)) =
      fun z => ENNReal.ofReal (rate μS) * μS (Set.Ioi z) := by
    funext z; rw [ENNReal.ofReal_mul (rate_nonneg hS), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  unfold eqLaw
  rw [hden, lintegral_withDensity_eq_lintegral_mul _
    (by exact measurable_const.mul hdm : Measurable (fun z => ENNReal.ofReal (rate μS) * μS (Set.Ioi z))) hf]
  simp only [Pi.mul_apply]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul (ENNReal.ofReal (rate μS)) (f := fun a => μS (Set.Ioi a) * f a) (hdm.mul hf)]
  congr 1
  have h1 : ∀ z, μS (Set.Ioi z) * f z = ∫⁻ x, (Set.Ioi z).indicator (fun _ => f z) x ∂μS := by
    intro z; rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const, mul_comm]
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr; intro x
    have h2 : ∀ z, (Set.Ioi z).indicator (fun _ => f z) x = (Set.Iio x).indicator f z := by
      intro z; by_cases h : z < x <;> simp [Set.indicator, h]
    simp_rw [h2]
    rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
    exact setLIntegral_congr Ioo_ae_eq_Ioc
  · have : Function.uncurry (fun z x => (Set.Ioi z).indicator (fun _ => f z) x) =
        fun q : ℝ × ℝ => if q.1 < q.2 then f q.1 else 0 := by
      funext q; simp [Set.indicator, Function.uncurry]
    rw [this]
    exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hf.comp measurable_fst) measurable_const).aemeasurable

lemma setLIntegral_Ioc_shift (f : ℝ → ENNReal) (s x : ℝ) :
    ∫⁻ r in Set.Ioc 0 x, f (r + s) = ∫⁻ u in Set.Ioc s (s + x), f u := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  conv_rhs => rw [← lintegral_add_right_eq_self _ s]
  congr 1; funext r
  by_cases h : r ∈ Set.Ioc 0 x
  · have : r + s ∈ Set.Ioc s (s + x) := ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [Set.indicator_of_mem h, Set.indicator_of_mem this]
  · have : r + s ∉ Set.Ioc s (s + x) := fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem this]

lemma measurable_G (h : ℝ → ENNReal) (hh : Measurable h) :
    Measurable (fun p : ℝ × ℝ => ∫⁻ u in Set.Ioc p.1 (p.1 + p.2), h u) := by
  have : (fun p : ℝ × ℝ => ∫⁻ u in Set.Ioc p.1 (p.1 + p.2), h u) = fun p => ∫⁻ u,
      (fun q : (ℝ × ℝ) × ℝ => if q.1.1 < q.2 ∧ q.2 ≤ q.1.1 + q.1.2 then h q.2 else 0) (p, u) := by
    funext p; rw [← lintegral_indicator measurableSet_Ioc]
    congr 1; funext u; simp [Set.indicator, Set.mem_Ioc]
  rw [this]
  refine Measurable.lintegral_prod_right'
    (f := fun q : (ℝ × ℝ) × ℝ => if q.1.1 < q.2 ∧ q.2 ≤ q.1.1 + q.1.2 then h q.2 else 0) ?_
  refine Measurable.ite ?_ (hh.comp measurable_snd) measurable_const
  exact (measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.fst.add measurable_fst.snd))

section single
variable {μS : Measure ℝ} [IsProbabilityMeasure μS] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma step_k (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (h : ℝ → ENNReal) (hh : Measurable h) (k : ℕ) :
    ∫⁻ ω, h (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) ∂P =
      ENNReal.ofReal (rate μS) * ∫⁻ ω, (∫⁻ u in Set.Ioc (∑ j ∈ Finset.range k, Y (some j) ω)
        (∑ j ∈ Finset.range k, Y (some j) ω + Y (some k) ω), h u) ∂P := by
  set Sk : Ω → ℝ := fun ω => ∑ j ∈ Finset.range k, Y (some j) ω with hSk
  have hSkm : Measurable Sk := Finset.measurable_sum _ fun j _ => hY _
  have hSk' : Sk = ∑ o ∈ (Finset.range k).map ⟨some, Option.some_injective _⟩, Y o := by
    funext ω; simp [hSk, Finset.sum_apply]
  have hind0 : IndepFun Sk (Y none) P := by
    rw [hSk']; exact hind.indepFun_finsetSum_of_notMem hY (by simp)
  have hindk : IndepFun Sk (Y (some k)) P := by
    rw [hSk']; exact hind.indepFun_finsetSum_of_notMem hY (by simp)
  have hF : Measurable (fun p : ℝ × ℝ => h (p.2 + p.1)) := hh.comp (measurable_snd.add measurable_fst)
  have e1 : ∫⁻ ω, h (Y none ω + Sk ω) ∂P = ∫⁻ s, ∫⁻ r, h (r + s) ∂(eqLaw μS) ∂(P.map Sk) := by
    have := (indepFun_iff_map_prod_eq_prod_map_map hSkm.aemeasurable (hY none).aemeasurable).mp hind0
    rw [← h0]
    calc ∫⁻ ω, h (Y none ω + Sk ω) ∂P
        = ∫⁻ p, h (p.2 + p.1) ∂(P.map (fun ω => (Sk ω, Y none ω))) := by
          rw [lintegral_map hF (hSkm.prodMk (hY none))]
      _ = _ := by rw [this, lintegral_prod _ hF.aemeasurable]
  have e2 : ∀ s, ∫⁻ r, h (r + s) ∂(eqLaw μS) =
      ENNReal.ofReal (rate μS) * ∫⁻ x, (∫⁻ u in Set.Ioc s (s + x), h u) ∂μS := by
    intro s
    rw [lintegral_eqLaw hS (fun r => h (r + s)) (hh.comp (measurable_add_const s))]
    congr 1; apply lintegral_congr; intro x
    exact setLIntegral_Ioc_shift h s x
  rw [e1]; simp_rw [e2]
  rw [lintegral_const_mul _ (measurable_G h hh).lintegral_prod_right']
  congr 1
  have := (indepFun_iff_map_prod_eq_prod_map_map hSkm.aemeasurable (hY (some k)).aemeasurable).mp hindk
  rw [← h1 k, ← lintegral_prod _ (measurable_G h hh).aemeasurable, ← this,
    lintegral_map (measurable_G h hh) (hSkm.prodMk (hY _))]

lemma tele (h : ℝ → ENNReal) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (K : ℕ) :
    ∑ k ∈ Finset.range K, (∫⁻ u in Set.Ioc (∑ j ∈ Finset.range k, X j)
      (∑ j ∈ Finset.range k, X j + X k), h u) = ∫⁻ u in Set.Ioc 0 (∑ j ∈ Finset.range K, X j), h u := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← lintegral_union measurableSet_Ioc
      (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
    rw [Set.Ioc_union_Ioc_eq_Ioc (Finset.sum_nonneg fun j _ => hX j) (by linarith [hX K])]

lemma good_single (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS) :
    ∀ᵐ ω ∂P, 0 < Y none ω ∧ (∀ j, 0 ≤ Y (some j) ω) ∧
      ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, Y (some j) ω := by
  have ha : ∀ᵐ ω ∂P, 0 < Y none ω := by
    rw [ae_iff]
    have : {ω | ¬ 0 < Y none ω} = Y none ⁻¹' Set.Iic 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY none) measurableSet_Iic, h0]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have hb : ∀ᵐ ω ∂P, ∀ j, 0 ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro j
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ Y (some j) ω} = Y (some j) ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    exact hS.nonneg
  obtain ⟨ε, hε, hp⟩ := exists_eps μS hS
  have hq : μS (Set.Iio ε) < 1 := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have hindX : iIndepFun (fun j : ℕ => Y (some j)) P :=
    hind.precomp (g := fun j : ℕ => (some j : Option ℕ)) (Option.some_injective _)
  have hc : ∀ᵐ ω ∂P, ∀ N, ∃ j ≥ N, ε ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro N
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    intro M
    have hsub : {ω | ¬ ∃ j ≥ N, ε ≤ Y (some j) ω} ⊆
        ⋂ j ∈ Finset.Ico N (N + M), Y (some j) ⁻¹' Set.Iio ε := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Finset.mem_Ico]
      intro j hj; exact hω j hj.1
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [hindX.meas_biInter (fun j _ => ⟨Set.Iio ε, measurableSet_Iio, rfl⟩)]
    have : ∀ j, P (Y (some j) ⁻¹' Set.Iio ε) = μS (Set.Iio ε) := by
      intro j
      rw [← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    simp only [this, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  filter_upwards [ha, hb, hc] with ω hω1 hω2 hω3
  refine ⟨hω1, hω2, fun t => ?_⟩
  have hfin := diverge _ hω2 ε hε hω3 0 t
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, ?_⟩
  by_contra hcon
  have : N + 1 ∈ {k : ℕ | 0 + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
    simp only [Set.mem_ofPred_eq, zero_add]; exact not_lt.mp hcon
  have := hN this; omega

theorem renewal_measure (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (h : ℝ → ENNReal) (hh : Measurable h) :
    ∑' k, ∫⁻ ω, h (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) ∂P =
      ENNReal.ofReal (rate μS) * ∫⁻ u in Set.Ioi 0, h u := by
  simp_rw [step_k hS Y hY hind h0 h1 h hh]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_eq_iSup_nat]
  have hSm : ∀ k, Measurable (fun ω => ∑ j ∈ Finset.range k, Y (some j) ω) :=
    fun k => Finset.measurable_sum _ fun j _ => hY _
  have hmeas : ∀ k, Measurable (fun ω => ∫⁻ u in Set.Ioc (∑ j ∈ Finset.range k, Y (some j) ω)
      (∑ j ∈ Finset.range k, Y (some j) ω + Y (some k) ω), h u) :=
    fun k => (measurable_G h hh).comp ((hSm k).prodMk (hY _))
  simp_rw [← lintegral_finsetSum _ (fun k _ => hmeas k)]
  have hae := good_single hS Y hY hind h0 h1
  have e : ∀ K, ∫⁻ ω, ∑ k ∈ Finset.range K, (∫⁻ u in Set.Ioc (∑ j ∈ Finset.range k, Y (some j) ω)
      (∑ j ∈ Finset.range k, Y (some j) ω + Y (some k) ω), h u) ∂P =
      ∫⁻ ω, (∫⁻ u in Set.Ioc 0 (∑ j ∈ Finset.range K, Y (some j) ω), h u) ∂P := by
    intro K
    exact lintegral_congr_ae (hae.mono fun ω hω => tele h _ hω.2.1 K)
  simp_rw [e]
  have hmono : ∀ᵐ ω ∂P, Monotone fun K => ∫⁻ u in Set.Ioc 0 (∑ j ∈ Finset.range K, Y (some j) ω), h u := by
    filter_upwards [hae] with ω hω
    intro K K' hKK'
    apply lintegral_mono_set
    apply Set.Ioc_subset_Ioc le_rfl
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKK')
      (fun i _ _ => hω.2.1 i)
  have hmK : ∀ K, AEMeasurable (fun ω => ∫⁻ u in Set.Ioc 0 (∑ j ∈ Finset.range K, Y (some j) ω), h u) P := by
    intro K
    have := (measurable_G h hh).comp ((measurable_const (a := (0:ℝ))).prodMk (hSm K))
    refine this.aemeasurable.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp
  rw [← lintegral_iSup' hmK hmono]
  rw [lintegral_congr_ae (g := fun _ => ∫⁻ u in Set.Ioi 0, h u)]
  · simp
  filter_upwards [hae] with ω hω
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  rw [← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_iSup]
  · congr 1; funext u
    apply le_antisymm
    · exact iSup_le fun K => Set.indicator_le_indicator_of_subset Set.Ioc_subset_Ioi_self
        (fun _ => bot_le) u
    · by_cases hu : u ∈ Set.Ioi (0:ℝ)
      · obtain ⟨K, hK⟩ := hω.2.2 u
        refine le_iSup_of_le K ?_
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem
          (show u ∈ Set.Ioc 0 (∑ j ∈ Finset.range K, Y (some j) ω) from ⟨hu, hK.le⟩)]
      · rw [Set.indicator_of_notMem hu]; exact bot_le
  · intro K; exact hh.indicator measurableSet_Ioc
  · intro K K' hKK' u
    apply Set.indicator_le_indicator_of_subset _ (fun _ => bot_le)
    apply Set.Ioc_subset_Ioc le_rfl
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKK')
      (fun i _ _ => hω.2.1 i)

end single
end RenAux
end GIGnBounds.Tail

open GIGnBounds.Tail

theorem solution (μS : Measure ℝ) [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o)) (hind : iIndepFun Y P)
    (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (h : ℝ → ENNReal) (hh : Measurable h) :
    ∑' k, ∫⁻ ω, h (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) ∂P =
      ENNReal.ofReal (rate μS) * ∫⁻ u in Set.Ioi 0, h u :=
  GIGnBounds.Tail.RenAux.renewal_measure hS Y hY hind h0 h1 h hh
