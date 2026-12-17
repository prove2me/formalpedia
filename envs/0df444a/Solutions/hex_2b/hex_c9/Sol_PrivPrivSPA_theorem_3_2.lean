-- Prove2me | solution 1 for PrivPrivSPA.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:51:39.012196+00:00
-- url     : https://prove2.me/submissions/1abce668-aa0e-4c4a-8298-860bfb1ed4cd

import Theorems.hex_43.hex_6f.Thm_PrivPrivSPA_midpoint_winner_structure
import Theorems.hex_aa.hex_57.Thm_PrivPrivSPA_no_crossing_forces_truth
import Theorems.hex_82.hex_11.Thm_PrivPrivSPA_min_pair_le_secmax
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA MeasureTheory ProbabilityTheory
variable {N : ℕ} {P : SymPrior N}
private instance (I : RealInfo P) : IsProbabilityMeasure I.sigLaw := by
  unfold InfoStructure.sigLaw
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
private instance (I : RealInfo P) : IsMarkovKernel (postOf I.π) := by unfold postOf; infer_instance
private lemma disintegration (I : RealInfo P) :
    I.sigLaw ⊗ₘ postOf I.π = I.π.map Prod.swap := by
  have he : (I.π.map Prod.swap).fst = I.sigLaw := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    rfl
  rw [← he,postOf,Measure.disintegrate]

private lemma posterior_bounds (I : RealInfo P) :
    ∀ᵐ s ∂I.sigLaw, ∀ᵐ v ∂postOf I.π s, ∀ i, v i ∈ Set.Icc (0:ℝ) 1 := by
  have hs : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  rw [← I.fst_eq] at hs
  apply Measure.ae_ae_of_ae_compProd (p := fun z : (Fin N → ℝ) × (Fin N → ℝ) => ∀ i, z.2 i ∈ Set.Icc (0:ℝ) 1)
  rw [disintegration]
  apply (ae_map_iff measurable_swap.aemeasurable ?_).mpr
  swap
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hs] with p hp i
  exact P.V_subset (P.support_subset _ hp i)

private lemma mean_le_winner {N : ℕ} (P : SymPrior N) (I : RealInfo P)
    (hWD : WinnerDominanceUniqueTop I) :
    ∀ᵐ s ∂I.sigLaw, ∀ i, IsUniqueTop s i → ∀ j,
      interim (postOf I.π) s j ≤ interim (postOf I.π) s i := by
  filter_upwards [hWD,posterior_bounds I] with s hd hv
  intro i hi j
  let : Nonempty (Fin N) := ⟨i⟩
  have hm : s i = maxv s := le_antisymm (le_ciSup (Finite.bddAbove_range s) i)
    (ciSup_le fun k => by
      by_cases he : k = i
      · simp [he]
      · exact (hi k he).le)
  let : IsMarkovKernel (postOf I.π) := by unfold postOf; infer_instance
  have hin (k) : Integrable (fun v : Fin N → ℝ => v k) (postOf I.π s) := by
    apply (integrable_const (1 : ℝ)).mono' (measurable_pi_apply k).aestronglyMeasurable
    filter_upwards [hv] with v h
    exact (Real.norm_of_nonneg (h k).1).trans_le (h k).2
  unfold interim
  apply integral_mono_ae (hin j) (hin i)
  have ha : ∀ᵐ v ∂postOf I.π s, ¬ v i < maxv v := ae_iff.mpr (by
    convert hd i hi hm using 2
    ext v
    simp)
  filter_upwards [ha] with v h
  exact (le_ciSup (Finite.bddAbove_range v) j).trans (le_of_not_gt h)

private lemma maxMeas {N : ℕ} : Measurable (@maxv N) := by
  exact Measurable.iSup fun i => measurable_pi_apply i
private lemma secMeas {N : ℕ} : Measurable (@secmax N) := by
  exact Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
private lemma allocMeas {N : ℕ} (i : Fin N) : Measurable (fun b => alloc b i) := by
  classical
  have hm (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) maxMeas
  have hn : Measurable (fun b : Fin N → ℝ => (numMax b : ℝ)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hm j) measurable_const measurable_const
  exact (hn.inv).ite (hm i) measurable_const
private lemma alloc_sum {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) :
    ∑ i, alloc b i = 1 := by
  classical
  have ht : (Finset.univ.filter (fun i => b i = maxv b)).Nonempty := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := b)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hn : numMax b ≠ 0 := ht.card_pos.ne'
  simp only [alloc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (numMax b : ℝ) * _ = 1
  simp [hn]
private lemma alloc_bounds {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) (i : Fin N) :
    0 ≤ alloc b i ∧ alloc b i ≤ 1 := by
  have h (j) : 0 ≤ alloc b j := by unfold alloc; split <;> positivity
  exact ⟨h i, (Finset.single_le_sum (f := fun j => alloc b j) (fun j _ => h j)
    (Finset.mem_univ i)).trans_eq (alloc_sum b)⟩
section
variable {N : ℕ} {P : SymPrior N} {S : Fin N → Type} [∀ i, MeasurableSpace (S i)]
private lemma bid_meas (σ : (i : Fin N) → MixedStrategy (S i)) : Measurable (bidLaw σ) := by
  have (s : (i : Fin N) → S i) : IsProbabilityMeasure (bidLaw σ s) := by
    unfold bidLaw
    infer_instance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [bidLaw, Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => ((σ i).κ.measurable_coe (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)

end

private lemma truthful_law {N : ℕ} (c : ℝ) (s : Fin N → ℝ) :
    bidLaw (truthful N c) s = Measure.dirac (fun i => max 0 (min (s i) c)) := by
  classical
  unfold bidLaw
  apply Measure.pi_eq
  intro t ht
  simp only [truthful, Kernel.deterministic_apply]
  by_cases h : ∀ i, max 0 (min (s i) c) ∈ t i
  · rw [Measure.dirac_apply_of_mem]
    · simp [Measure.dirac_apply_of_mem (h _)]
    · exact fun i _ => h i
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
    simp only [Set.indicator_of_notMem (show (fun j => max 0 (min (s j) c)) ∉ Set.univ.pi t from
      fun H => hi (H i (Set.mem_univ i)))]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Measure.dirac_apply' _ (ht i),hi]

private lemma unique_ae {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (I : RealInfo P)
    (hind : I.IsPrivatePrivate) (hat : ∀ i, NullSingletonClass (I.sigMarg i)) :
    ∀ᵐ s ∂I.sigLaw, ∃ i, IsUniqueTop s i := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hpair (i j : Fin N) : ∀ᵐ p ∂I.π, i ≠ j → p.2 i ≠ p.2 j := by
    by_cases hij : i = j
    · simp [hij]
    · have hprod : ∀ᵐ z ∂(I.sigMarg i).prod (I.sigMarg j), z.1 ≠ z.2 := by
        have : IsFiniteMeasure (I.sigMarg j) := by unfold InfoStructure.sigMarg; infer_instance
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
        filter_upwards with x
        filter_upwards [(I.sigMarg j).ae_ne x] with y hy using Ne.symm hy
      have eq := (hind.indepFun hij).map_prod_eq_prod_map_map
        (((measurable_pi_apply i).comp measurable_snd).aemeasurable)
        (((measurable_pi_apply j).comp measurable_snd).aemeasurable)
      change _ = (I.sigMarg i).prod (I.sigMarg j) at eq
      rw [← eq] at hprod
      filter_upwards [ae_of_ae_map (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd)).aemeasurable hprod] with p hp using fun _ => hp
  have hdist : ∀ᵐ s ∂I.sigLaw, ∀ i j, i ≠ j → s i ≠ s j := by
    apply (ae_map_iff measurable_snd.aemeasurable ?_).mpr
    · exact ae_all_iff.mpr fun i => ae_all_iff.mpr (hpair i)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  filter_upwards [hdist] with s hs
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := s)
  exact ⟨i,fun j hj => lt_of_le_of_ne ((le_ciSup (Finite.bddAbove_range s) j).trans_eq hi.symm) (hs j i hj)⟩
private lemma deviation_bound {N : ℕ} (hN : 2 ≤ N) (s d : Fin N → ℝ) (i : Fin N)
    (hother : ∀ j ≠ i, d j = s j) (x : ℝ) (hx : x ≤ secmax s) :
    alloc d i * (x - secmax d) ≤ 0 := by
  classical
  by_cases hi : d i = maxv d
  · have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨k,hk⟩ := exists_ne i
    let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
    have hs : secmax s ≤ s j := by
      rw [hj]
      exact ciInf_le (Finite.bddBelow_range (fun t : Fin N => ⨆ j : {j : Fin N // j ≠ t}, s j)) i
    have hd : d j ≤ d i := hi ▸ le_ciSup (Finite.bddAbove_range d) (j : Fin N)
    have H := min_pair_le_secmax d (j : Fin N) i j.2
    rw [min_eq_left hd,hother _ j.2] at H
    exact mul_nonpos_of_nonneg_of_nonpos (by simp [alloc,hi]) (sub_nonpos.mpr (hx.trans (hs.trans H)))
  · simp [alloc,hi]

private lemma integrate_post_bids (I : RealInfo P) (σ : (i : Fin N) → MixedStrategy ℝ)
    (f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ s v, (∀ i, v i ∈ Set.Icc 0 1) → ∀ᵐ d ∂bidLaw σ s, ‖f (v,d)‖ ≤ C) :
    (∫ p, ∫ d, f (p.1,d) ∂bidLaw σ p.2 ∂I.π) =
    ∫ s, ∫ d, ∫ v, f (v,d) ∂postOf I.π s ∂bidLaw σ s ∂I.sigLaw := by
  let K : Kernel ((Fin N → ℝ) × (Fin N → ℝ)) (Fin N → ℝ) :=
    ⟨fun z => bidLaw σ z.1, (bid_meas σ).comp measurable_fst⟩
  let : IsMarkovKernel K := ⟨fun z => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩
  let F (z : (Fin N → ℝ) × (Fin N → ℝ)) := ∫ d, f (z.2,d) ∂K z
  have hF : StronglyMeasurable F := StronglyMeasurable.integral_kernel_prod_right' (κ := K)
    ((hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable)
  have hmu : ∀ᵐ z ∂(I.sigLaw ⊗ₘ postOf I.π), ∀ i, z.2 i ∈ Set.Icc (0:ℝ) 1 := by
    apply Measure.ae_compProd_of_ae_ae _ (posterior_bounds I)
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc
  have hInt : Integrable F (I.sigLaw ⊗ₘ postOf I.π) := by
    apply (integrable_const C).mono' hF.aestronglyMeasurable
    filter_upwards [hmu] with z hz
    simpa [F,Measure.real_def] using
      (norm_integral_le_of_norm_le_const (μ := K z) (hC z.1 z.2 hz))
  calc
    _ = ∫ z, F z ∂(I.π.map Prod.swap) := (integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ s, ∫ v, F (s,v) ∂postOf I.π s ∂I.sigLaw := by rw [← disintegration,Measure.integral_compProd hInt]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [posterior_bounds I] with s hs
      let : IsProbabilityMeasure (bidLaw σ s) := by unfold bidLaw; infer_instance
      apply integral_integral_swap (μ := postOf I.π s) (ν := bidLaw σ s) (f := fun v d => f (v,d))
      apply (integrable_const C).mono' hf.aestronglyMeasurable
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm measurable_const)).mpr
      filter_upwards [hs] with v hv using hC s v hv

private lemma payoff_post (hN : 2 ≤ N) (I : RealInfo P) (σ : Fin N → MixedStrategy ℝ)
    (hσ : ∀ i, InBidSpace P.vbar (σ i)) (i : Fin N) :
    I.bidderSurplus σ i = ∫ s, ∫ d, alloc d i * (interim (postOf I.π) s i - secmax d)
      ∂bidLaw σ s ∂I.sigLaw := by
  let : Nonempty (Fin N) := ⟨i⟩
  let f (z : (Fin N → ℝ) × (Fin N → ℝ)) := alloc z.2 i * (z.1 i - secmax z.2)
  have hf : Measurable f := ((allocMeas i).comp measurable_snd).mul
    (((measurable_pi_apply i).comp measurable_fst).sub (secMeas.comp measurable_snd))
  trans ∫ s, ∫ d, ∫ v, f (v,d) ∂postOf I.π s ∂bidLaw σ s ∂I.sigLaw
  · apply integrate_post_bids I σ f hf 1
    intro s v hv
    have hall (j : Fin N) : ∀ᵐ d ∂bidLaw σ s, d j ∈ Set.Icc 0 P.vbar :=
      Measure.tendsto_eval_ae_ae (μ := fun k => (σ k).κ (s k)) (i := j) (ae_iff.mpr (hσ j (s j)))
    filter_upwards [ae_all_iff.mpr hall] with d hd
    obtain ⟨k,hk⟩ := exists_eq_ciInf_of_finite (f := fun k : Fin N => ⨆ j : {j : Fin N // j ≠ k}, d j)
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨l,hl⟩ := exists_ne k
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨l,hl⟩⟩
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ k} => d j)
    have he : secmax d = d j := (hj.trans hk).symm
    change |alloc d i * (v i - secmax d)| ≤ 1
    rw [abs_mul, abs_of_nonneg (alloc_bounds _ _).1,he]
    apply mul_le_one₀ (alloc_bounds _ _).2 (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [(hv i).1,(hd j).2,(P.V_subset P.vbar_isGreatest.1).2],
      by linarith [(hv i).2,(hd j).1]⟩
  · apply integral_congr_ae
    filter_upwards [posterior_bounds I] with s hs
    apply integral_congr_ae
    filter_upwards with d
    have hi : Integrable (fun v : Fin N → ℝ => v i) (postOf I.π s) := by
      apply (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable
      filter_upwards [hs] with v hv using (Real.norm_of_nonneg (hv i).1).trans_le (hv i).2
    simp [f,integral_const_mul,integral_sub hi (integrable_const _),interim]

private lemma unique_eq {s : Fin N → ℝ} {k : Fin N} (hu : IsUniqueTop s k) :
    s k = maxv s ∧ ∀ i, s i = maxv s → i = k := by
  let : Nonempty (Fin N) := ⟨k⟩
  have hk : s k = maxv s := le_antisymm (le_ciSup (Finite.bddAbove_range s) k)
    (ciSup_le fun j => by
      by_cases h : j = k
      · simp [h]
      · exact (hu j h).le)
  refine ⟨hk, fun i hi => ?_⟩
  by_contra h
  exact (hu i h).ne (hi.trans hk.symm)

private lemma efficient_wd (I : RealInfo P)
    (huniq : ∀ᵐ s ∂I.sigLaw, ∃ i, IsUniqueTop s i)
    (hbid : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Icc 0 P.vbar)
    (hwd : WinnerDominanceUniqueTop I) : I.IsEfficient (truthful N P.vbar) := by
  classical
  have ha : ∀ᵐ z ∂(I.sigLaw ⊗ₘ postOf I.π), ∑ i, alloc z.1 i * z.2 i = maxv z.2 := by
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => ((allocMeas i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd)) (maxMeas.comp measurable_snd)
    filter_upwards [huniq,hwd] with s hs hw
    obtain ⟨k,hk⟩ := hs
    let : Nonempty (Fin N) := ⟨k⟩
    obtain ⟨hm,honly⟩ := unique_eq hk
    have hz := hw k hk hm
    have hv : ∀ᵐ v ∂postOf I.π s, ¬ v k < maxv v := ae_iff.mpr (by
      convert hz using 2
      ext v
      simp)
    filter_upwards [hv] with v hv
    calc
      _ = ∑ i, alloc s i * maxv v := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : s i = maxv s
        · obtain rfl := honly i h
          exact congrArg (alloc s i * ·) (le_antisymm (le_ciSup (Finite.bddAbove_range v) i) (le_of_not_gt hv))
        · simp [alloc,h]
      _ = _ := by rw [← Finset.sum_mul, alloc_sum, one_mul]
  rw [disintegration] at ha
  unfold InfoStructure.IsEfficient InfoStructure.welfare SymPrior.welMax
  rw [← I.fst_eq,integral_map measurable_fst.aemeasurable maxMeas.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_map measurable_swap.aemeasurable ha,
    ae_of_ae_map measurable_snd.aemeasurable hbid] with p hp hb
  have clip : (fun j => max 0 (min (p.2 j) P.vbar)) = p.2 := funext fun j => by
    rw [min_eq_left (hb j).2,max_eq_right (hb j).1]
  simp only [truthful_law, clip,integral_dirac]
  exact hp

private lemma unique_alloc {s : Fin N → ℝ} {k : Fin N} (hu : IsUniqueTop s k) :
    alloc s k = 1 := by
  classical
  obtain ⟨hk,honly⟩ := unique_eq hu
  have h : Finset.univ.filter (fun i => s i = maxv s) = {k} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨honly j,fun e => e ▸ hk⟩
  simp [alloc,hk,numMax,h]

private lemma strict_point {N : ℕ} (hN : 2 ≤ N) (s d : Fin N → ℝ) (i k : Fin N)
    (hu : IsUniqueTop s k) (hd : ∀ j ≠ i, d j = s j) (x : ℝ)
    (hwin : i = k → secmax s < x) (hlose : i ≠ k → x < s k) :
    alloc d i * (x-secmax d) ≤ alloc s i * (x-secmax s) ∧
    (alloc d i * (x-secmax d) = alloc s i * (x-secmax s) →
      ¬ ((∀ j ≠ i, d i < s j ∧ s j < s i) ∨ (∀ j ≠ i, s i < s j ∧ s j < d i))) := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨k',hk'⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k',hk'⟩⟩
  let r := ⨆ j : {j : Fin N // j ≠ i}, s j
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  change s j = r at hj
  have hr (l : Fin N) (hl : l ≠ i) : s l ≤ r := le_ciSup (Finite.bddAbove_range (fun j : {j : Fin N // j ≠ i} => s j)) (⟨l,hl⟩ : {l : Fin N // l ≠ i})
  have hprice (z : Fin N → ℝ) (hz : ∀ l ≠ i, z l = s l) (ht : z i = maxv z) :
      secmax z = r := by
    have hd' : z j ≤ z i := ht ▸ le_ciSup (Finite.bddAbove_range z) (j : Fin N)
    have hmin := min_pair_le_secmax z (j:Fin N) i j.2
    rw [min_eq_left hd',hz _ j.2,hj] at hmin
    refine le_antisymm ((ciInf_le (Finite.bddBelow_range (fun t : Fin N => ⨆ l : {l : Fin N // l ≠ t}, z l)) i).trans ?_) hmin
    exact ciSup_le fun l => (hz l l.2).le.trans (hr l l.2)
  have hpay (z : Fin N → ℝ) (hz : ∀ l ≠ i, z l = s l) :
      alloc z i * (x-secmax z) = alloc z i * (x-r) := by
    by_cases h : z i = maxv z
    · rw [hprice z hz h]
    · simp [alloc,h]
  rw [hpay d hd,hpay s (fun _ _ => rfl)]
  by_cases hi : i=k
  · subst k
    have hx : 0 < x-r := sub_pos.mpr ((hprice s (fun _ _ => rfl) (unique_eq hu).1) ▸ hwin rfl)
    rw [unique_alloc hu,one_mul]
    constructor
    · exact mul_le_of_le_one_left hx.le (alloc_bounds d i).2
    · intro he hc
      rcases hc with hl|hh
      · have hn : d i ≠ maxv d := by
          intro H
          exact (hl j j.2).1.not_ge ((hd j j.2) ▸ (H ▸ le_ciSup (Finite.bddAbove_range d) (j:Fin N)))
        simp [alloc,hn] at he
        linarith
      · exact (hu j j.2).not_gt (hh j j.2).1
  · have hsi : s i ≠ maxv s := fun h => hi ((unique_eq hu).2 i h)
    have hrk : r = s k := le_antisymm (ciSup_le fun l => by
      by_cases h : (l : Fin N) = k
      · simp [h]
      · exact (hu l h).le) (hr k (Ne.symm hi))
    have hx : x-r < 0 := sub_neg.mpr (hrk ▸ hlose hi)
    rw [show alloc s i = 0 by simp [alloc,hsi],zero_mul]
    constructor
    · exact mul_nonpos_of_nonneg_of_nonpos (alloc_bounds d i).1 hx.le
    · intro he hc
      rcases hc with hl|hh
      · exact (hu i hi).not_gt (hl k (Ne.symm hi)).2
      · have hu' : IsUniqueTop d i := fun l hl => (hd l hl) ▸ (hh l hl).2
        rw [unique_alloc hu',one_mul] at he
        linarith
private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

private lemma compare_kernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] (Q : Kernel X Y) [IsMarkovKernel Q]
    (F : X × Y → ℝ) (hF : Measurable F) (G : X → ℝ) (hG : Measurable G)
    (h1 : ∀ᵐ s ∂ν, ∀ᵐ d ∂Q s, ‖F (s,d)‖ ≤ 1) (h2 : ∀ᵐ s ∂ν, ‖G s‖ ≤ 1)
    (hle : ∀ᵐ s ∂ν, ∀ᵐ d ∂Q s, F (s,d) ≤ G s) :
    (∫ s, ∫ d, F (s,d) ∂Q s ∂ν) ≤ ∫ s, G s ∂ν ∧
    ((∫ s, ∫ d, F (s,d) ∂Q s ∂ν) = ∫ s, G s ∂ν → ∀ᵐ s ∂ν, ∀ᵐ d ∂Q s, F (s,d) = G s) := by
  have hi : ∀ᵐ s ∂ν, Integrable (fun d => F (s,d)) (Q s) := h1.mono fun s hs =>
    (integrable_const (1:ℝ)).mono' ((hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) hs
  have hI : Integrable (fun s => ∫ d, F (s,d) ∂Q s) ν := by
    apply (integrable_const (1:ℝ)).mono' (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := Q)).aestronglyMeasurable
    exact h1.mono fun s hs => by simpa [Measure.real_def] using norm_integral_le_of_norm_le_const hs
  have hJ := (integrable_const (μ := ν) (1:ℝ)).mono' hG.aestronglyMeasurable h2
  have hl : (fun s => ∫ d, F (s,d) ∂Q s) ≤ᵐ[ν] G := by
    filter_upwards [hi,hle] with s hs hh
    simpa using integral_mono_ae hs (integrable_const (G s)) hh
  refine ⟨integral_mono_ae hI hJ hl,fun he => ?_⟩
  filter_upwards [(integral_eq_iff_of_ae_le hI hJ hl).mp he,hi,hle] with s hs hsi hle'
  exact (integral_eq_iff_of_ae_le hsi (integrable_const (G s)) hle').mp (by simpa using hs)

private lemma strict_best (hN : 2 ≤ N) (I : RealInfo P) (a b : ℝ) (hab : a < b)
    (hLaw : I.sigLaw = Measure.pi (fun _ : Fin N => uniformIoo a b))
    (hmarg : ∀ i, I.sigMarg i = uniformIoo a b)
    (huniq : ∀ᵐ s ∂I.sigLaw, ∃ i, IsUniqueTop s i)
    (hbd : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Icc 0 P.vbar)
    (hWD : WinnerDominanceUniqueTop I)
    (hmid : ∀ᵐ s ∂I.sigLaw, ∀ i, IsUniqueTop s i → interim (postOf I.π) s i = (secmax s+maxv s)/2)
    (i : Fin N) (τ : MixedStrategy ℝ) (hτ : I.Admissible i τ) :
    I.bidderSurplus (Function.update (truthful N P.vbar) i τ) i ≤ I.bidderSurplus (truthful N P.vbar) i ∧
    (I.bidderSurplus (Function.update (truthful N P.vbar) i τ) i = I.bidderSurplus (truthful N P.vbar) i →
      ∀ᵐ t ∂I.sigMarg i, τ.κ t = (truthful N P.vbar i).κ t) := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  let σ := truthful N P.vbar
  let δ := Function.update σ i τ
  let Q : Kernel (Fin N → ℝ) (Fin N → ℝ) := ⟨bidLaw δ,bid_meas δ⟩
  let : IsMarkovKernel Q := ⟨fun s => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩
  let x (s : Fin N → ℝ) := interim (postOf I.π) s i
  have hx : Measurable x := ((measurable_pi_apply (X := fun _ : Fin N => ℝ) i).stronglyMeasurable.integral_kernel (κ := postOf I.π)).measurable
  let F (z : (Fin N → ℝ) × (Fin N → ℝ)) := alloc z.2 i * (x z.1-secmax z.2)
  let G (s : Fin N → ℝ) := alloc s i * (x s-secmax s)
  have hF : Measurable F := ((allocMeas i).comp measurable_snd).mul ((hx.comp measurable_fst).sub (secMeas.comp measurable_snd))
  have hG : Measurable G := (allocMeas i).mul (hx.sub secMeas)
  have ht (j : Fin N) : InBidSpace P.vbar (σ j) := by
    intro t
    have hmem : max 0 (min t P.vbar) ∈ Set.Icc (0:ℝ) P.vbar := ⟨le_max_left _ _,max_le (P.V_subset P.vbar_isGreatest.1).1 (min_le_right _ _)⟩
    simp [σ,truthful,Kernel.deterministic_apply,Measure.dirac_apply',hmem]
  have hδ (j : Fin N) : InBidSpace P.vbar (δ j) := by
    by_cases h : j = i
    · subst j; simpa [δ] using hτ.1
    · simpa [δ,h] using ht j
  have hpay : I.bidderSurplus δ i = ∫ s, ∫ d, F (s,d) ∂Q s ∂I.sigLaw := payoff_post hN I δ hδ i
  have htruth : I.bidderSurplus σ i = ∫ s, G s ∂I.sigLaw := by
    rw [payoff_post hN I _ ht]
    apply integral_congr_ae
    filter_upwards [hbd] with s hs
    have he : (fun j => max 0 (min (s j) P.vbar)) = s := funext fun j => by rw [min_eq_left (hs j).2,max_eq_right (hs j).1]
    simp [σ,truthful_law,he,G,x]
  have xbd : ∀ᵐ s ∂I.sigLaw, x s ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [posterior_bounds I] with s hs
    have hi : Integrable (fun v : Fin N → ℝ => v i) (postOf I.π s) := (integrable_const (1:ℝ)).mono'
      (measurable_pi_apply i).aestronglyMeasurable (hs.mono fun v h => (Real.norm_of_nonneg (h i).1).trans_le (h i).2)
    refine ⟨integral_nonneg_of_ae (hs.mono fun v h => (h i).1),?_⟩
    simpa [x,interim] using integral_mono_ae hi (integrable_const (1:ℝ)) (hs.mono fun v h => (h i).2)
  have bound (s d : Fin N → ℝ) (hs : x s ∈ Set.Icc (0:ℝ) 1) (hd : ∀ j, d j ∈ Set.Icc 0 P.vbar) : ‖F (s,d)‖ ≤ 1 := by
    obtain ⟨k,hk⟩ := price_member hN d
    change |alloc d i * (x s-secmax d)| ≤ 1
    rw [abs_mul,abs_of_nonneg (alloc_bounds _ _).1,← hk]
    apply mul_le_one₀ (alloc_bounds _ _).2 (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [hs.1,(hd k).2,(P.V_subset P.vbar_isGreatest.1).2],by linarith [hs.2,(hd k).1]⟩
  have hdB (s : Fin N → ℝ) : ∀ᵐ d ∂Q s, ∀ j, d j ∈ Set.Icc 0 P.vbar := ae_all_iff.mpr fun j =>
    Measure.tendsto_eval_ae_ae (μ := fun k => (δ k).κ (s k)) (i := j) (ae_iff.mpr (hδ j (s j)))
  have hOther {s : Fin N → ℝ} (hs : ∀ j, s j ∈ Set.Icc 0 P.vbar) :
      ∀ᵐ d ∂Q s, ∀ j ≠ i, d j = s j := by
    apply ae_all_iff.mpr
    intro j
    by_cases h : j=i
    · simp [h]
    · have H : ∀ᵐ d ∂Q s, d j = s j := by
        apply Measure.tendsto_eval_ae_ae (μ := fun k => (δ k).κ (s k)) (i := j) (U := {t | t = s j})
        simp [δ,σ,h,truthful,Kernel.deterministic_apply,min_eq_left (hs j).2,max_eq_right (hs j).1]
      exact H.mono fun d hd _ => hd
  let cross (s : Fin N → ℝ) (y : ℝ) := (∀ j ≠ i, y < s j ∧ s j < s i) ∨ (∀ j ≠ i, s i < s j ∧ s j < y)
  have point : ∀ᵐ s ∂I.sigLaw, ∀ᵐ d ∂Q s, F (s,d) ≤ G s ∧ (F (s,d) = G s → ¬ cross s (d i)) := by
    filter_upwards [huniq,hbd,hmid,mean_le_winner P I hWD] with s hq hb hm hw
    obtain ⟨k,hk⟩ := hq
    let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨j,hj⟩ := exists_ne k
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨j,hj⟩⟩
    obtain ⟨l,hl⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ k} => s j)
    have hprice : secmax s < s k := (ciInf_le (Finite.bddBelow_range (fun t : Fin N => ⨆ j : {j : Fin N // j ≠ t}, s j)) k).trans_lt
      (hl ▸ hk l l.2)
    have hmk := hm k hk
    rw [← (unique_eq hk).1] at hmk
    filter_upwards [hOther hb] with d hd
    apply strict_point hN s d i k hk hd
    · rintro rfl
      dsimp [x]
      linarith
    · intro _
      exact (hw k hk i).trans_lt (by linarith)
  have C := compare_kernel I.sigLaw Q F hF G hG
    (xbd.mono fun s hs => (hdB s).mono fun d hd => bound s d hs hd)
    (by filter_upwards [xbd,hbd] with s h hb using bound s s h hb)
    (point.mono fun s hs => hs.mono fun _ h => h.1)
  change I.bidderSurplus δ i ≤ I.bidderSurplus σ i ∧ _
  refine ⟨hpay.trans_le (C.1.trans_eq htruth.symm),?_⟩
  intro he
  have E := C.2 (hpay.symm.trans (he.trans htruth))
  have H : ∀ᵐ s ∂I.sigLaw, ∀ᵐ y ∂τ.κ (s i), ¬ cross s y := by
    filter_upwards [point,E] with s hs heq
    have Hs : ∀ᵐ d ∂Q s, ¬ cross s (d i) := by filter_upwards [hs,heq] with d hd hh using hd.2 hh
    have hmap : (Q s).map (Function.eval i) = τ.κ (s i) := by
      change (Measure.pi _).map _ = _
      rw [(measurePreserving_eval _ i).map_eq]
      simp [δ]
    rw [← hmap]
    apply (ae_map_iff (measurable_pi_apply i).aemeasurable ?_).mpr Hs
    change MeasurableSet {y | cross s y}ᶜ
    apply MeasurableSet.compl
    simp only [cross,Set.ofPred_or,Set.ofPred_forall,Set.ofPred_and]
    measurability
  rw [hLaw] at H
  have hEq := no_crossing_forces_truth a b hab i τ.κ H
  have hbown : ∀ᵐ t ∂I.sigMarg i, t ∈ Set.Icc 0 P.vbar := by
    have hj : I.sigLaw.map (Function.eval i) = I.sigMarg i := by
      rw [InfoStructure.sigLaw,Measure.map_map (measurable_pi_apply i) measurable_snd]; rfl
    rw [← hj]
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).mpr (hbd.mono fun _ h => h i)
  rw [← hmarg i] at hEq
  filter_upwards [hEq,hbown] with t ht hb
  simp [ht,truthful,Kernel.deterministic_apply,min_eq_left hb.2,max_eq_right hb.1]

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsPrivatePrivate ∧ I.IsStrictBNE σ ∧ I.IsEfficient σ ∧
        P.welMax - ε ≤ I.revenue σ := by
  classical
  obtain ⟨a,b,I,hεa,ha,hab,hb,hPP,hmarg,hadm,hWD,hmid⟩ := midpoint_winner_structure hN P hP ε hε
  have hatom (i : Fin N) : NullSingletonClass (I.sigMarg i) := by
    rw [hmarg]
    exact ⟨fun t => by simp [uniformIoo,Measure.smul_apply]⟩
  have hbds (i : Fin N) : ∀ᵐ t ∂I.sigMarg i, t ∈ Set.Ioo a b := by
    rw [hmarg]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  have hbox : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Ioo a b := by
    apply ae_all_iff.mpr
    intro i
    have hj : I.sigLaw.map (Function.eval i) = I.sigMarg i := by
      rw [InfoStructure.sigLaw,Measure.map_map (measurable_pi_apply i) measurable_snd]; rfl
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (hj ▸ hbds i)
  have hbd : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Icc 0 P.vbar :=
    hbox.mono fun s hs i => ⟨ha.trans (hs i).1.le,(hs i).2.le.trans hb⟩
  have hLaw : I.sigLaw = Measure.pi (fun _ : Fin N => uniformIoo a b) := by
    have H := (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((measurable_pi_apply i).comp measurable_snd).aemeasurable)).mp hPP
    change I.sigLaw = Measure.pi (fun i => I.sigMarg i) at H
    simpa only [hmarg] using H
  have huniq := unique_ae hN P I hPP hatom
  let σ := truthful N P.vbar
  have ht (j : Fin N) : InBidSpace P.vbar (σ j) := by
    intro t
    have hmem : max 0 (min t P.vbar) ∈ Set.Icc (0:ℝ) P.vbar := ⟨le_max_left _ _,max_le (P.V_subset P.vbar_isGreatest.1).1 (min_le_right _ _)⟩
    simp [σ,truthful,Kernel.deterministic_apply,Measure.dirac_apply',hmem]
  have best := strict_best hN I a b hab hLaw hmarg huniq hbd hWD hmid
  refine ⟨_,_,I,σ,hPP,⟨⟨fun i => ⟨ht i,hadm i⟩,fun i τ hτ => (best i τ hτ).1⟩,?_⟩,
    efficient_wd I huniq hbd hWD,?_⟩
  · intro i τ hτ hn
    exact lt_of_le_of_ne (best i τ hτ).1 (fun h => hn ((best i τ hτ).2 h))
  · have hsec : ∀ᵐ s ∂I.sigLaw, secmax s ∈ Set.Icc a b := by
      filter_upwards [hbox] with s hs
      obtain ⟨j,hj⟩ := price_member hN s
      rw [← hj]; exact ⟨(hs j).1.le,(hs j).2.le⟩
    have hi : Integrable secmax I.sigLaw := (integrable_const b).mono' secMeas.aestronglyMeasurable
      (hsec.mono fun _ h => (Real.norm_of_nonneg (ha.trans h.1)).trans_le h.2)
    have hl : a ≤ ∫ s, secmax s ∂I.sigLaw := by
      simpa using integral_mono_ae (integrable_const (μ := I.sigLaw) a) hi (hsec.mono fun _ h => h.1)
    apply (hεa.trans hl).trans_eq
    rw [InfoStructure.sigLaw,integral_map measurable_snd.aemeasurable secMeas.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hbd] with p hp
    have he : (fun j => max 0 (min (p.2 j) P.vbar)) = p.2 := funext fun j => by rw [min_eq_left (hp j).2,max_eq_right (hp j).1]
    simp [σ,truthful_law,he]
