-- Prove2me | solution 1 for PrivPrivSPA.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:20:49.898404+00:00
-- url     : https://prove2.me/submissions/66860b98-42ac-4894-bc2d-5d45c06a4017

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

private lemma interim_le_price {N : ℕ} (P : SymPrior N) (I : RealInfo P)
    (hWD : WinnerDominanceUniqueTop I) (hNRW : NoRentWinnerUniqueTop I) :
    ∀ᵐ s ∂I.sigLaw, ∀ i, IsUniqueTop s i → ∀ j,
      interim (postOf I.π) s j ≤ secmax s := by
  filter_upwards [hWD,hNRW,posterior_bounds I] with s hd hr hv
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
  rw [← hr i hi hm]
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

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (I : RealInfo P)
    (hPP : I.IsPrivatePrivate) (hatom : ∀ i, NullSingletonClass (I.sigMarg i))
    (hbid : ∀ i, ∀ᵐ t ∂(I.sigMarg i), t ∈ Set.Icc 0 P.vbar)
    (hWD : WinnerDominanceUniqueTop I) (hNRW : NoRentWinnerUniqueTop I) :
    (∀ i (τ : MixedStrategy ℝ), I.Admissible i τ →
      I.bidderSurplus (Function.update (truthful N P.vbar) i τ) i ≤
        I.bidderSurplus (truthful N P.vbar) i) ∧
    ((∀ i, I.BidRestricted i (truthful N P.vbar i)) → I.IsBNE (truthful N P.vbar)) ∧
    I.IsEfficient (truthful N P.vbar) ∧ I.surplus (truthful N P.vbar) = 0 := by
  classical
  have ht (i : Fin N) : InBidSpace P.vbar (truthful N P.vbar i) := by
    intro t
    have hmem : max 0 (min t P.vbar) ∈ Set.Icc (0:ℝ) P.vbar := ⟨le_max_left _ _,
      max_le (P.V_subset P.vbar_isGreatest.1).1 (min_le_right _ _)⟩
    simp [truthful,Kernel.deterministic_apply,Measure.dirac_apply',hmem]
  have hb : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Icc 0 P.vbar := by
    apply ae_all_iff.mpr
    intro i
    apply (ae_map_iff measurable_snd.aemeasurable ((measurable_pi_apply i) measurableSet_Icc)).mpr
    exact ae_of_ae_map (((measurable_pi_apply i).comp measurable_snd).aemeasurable) (hbid i)
  have hu := unique_ae hN P I hPP hatom
  have h0 (i : Fin N) : I.bidderSurplus (truthful N P.vbar) i = 0 := by
    rw [payoff_post hN I _ ht]
    apply integral_eq_zero_of_ae
    filter_upwards [hNRW,hu,hb] with s hr hs hbd
    obtain ⟨k,hk⟩ := hs
    have he : (fun j => max 0 (min (s j) P.vbar)) = s := funext fun j => by
      rw [min_eq_left (hbd j).2,max_eq_right (hbd j).1]
    simp only [truthful_law,he,integral_dirac]
    by_cases h : s i = maxv s
    · obtain rfl := (unique_eq hk).2 i h
      simp [interim,hr _ hk h]
    · simp [alloc,h]
  have hbest (i : Fin N) (τ : MixedStrategy ℝ) (hτ : I.Admissible i τ) :
      I.bidderSurplus (Function.update (truthful N P.vbar) i τ) i ≤ I.bidderSurplus (truthful N P.vbar) i := by
    let δ := Function.update (truthful N P.vbar) i τ
    have hδ (j : Fin N) : InBidSpace P.vbar (δ j) := by
      by_cases h : j = i
      · subst j
        simpa [δ] using hτ.1
      · simpa [δ,h] using ht j
    rw [h0,payoff_post hN I δ hδ]
    apply integral_nonpos_of_ae
    filter_upwards [hu,interim_le_price P I hWD hNRW,hb] with s hs hval hbd
    obtain ⟨k,hk⟩ := hs
    apply integral_nonpos_of_ae
    have H (j : Fin N) : ∀ᵐ d ∂bidLaw δ s, j ≠ i → d j = s j := by
      by_cases h : j = i
      · simp [h]
      · have hpoint : ∀ᵐ d ∂bidLaw δ s, d j = s j := by
          apply Measure.tendsto_eval_ae_ae (μ := fun l => (δ l).κ (s l)) (i := j) (U := {x | x = s j})
          simp [δ,h,truthful,Kernel.deterministic_apply,min_eq_left (hbd j).2,max_eq_right (hbd j).1]
        exact hpoint.mono fun d hd _ => hd
    filter_upwards [ae_all_iff.mpr H] with d hd
    exact deviation_bound hN s d i hd _ (hval k hk i)
  exact ⟨hbest,fun hr => ⟨fun i => ⟨ht i,hr i⟩,hbest⟩,efficient_wd I hu hb hWD,by simp [InfoStructure.surplus,h0]⟩
