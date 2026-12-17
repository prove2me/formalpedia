-- Prove2me | solution 1 for PrivPrivSPA.priority_signal_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:03:25.568524+00:00
-- url     : https://prove2.me/submissions/221d7874-e472-4841-b925-2ff39e0b889a

import Theorems.hex_82.hex_11.Thm_PrivPrivSPA_min_pair_le_secmax
import Theorems.hex_7f.hex_03.Thm_PrivPrivSPA_average_phiWin
open MeasureTheory ProbabilityTheory PrivPrivSPA
open MeasureTheory.Measure
open scoped ENNReal
variable {N : ℕ}
private lemma uniform_prob {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (uniformIoo a b) := by
  constructor
  simp [uniformIoo,Real.volume_Ioo,ENNReal.inv_mul_cancel,ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)]
private lemma msbar (a b : ℝ) (i : Fin N) : MeasurableSet (sbar a b i) := by
  unfold sbar
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
    (measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j))
private lemma iid_distinct (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ s ∂Measure.pi (fun _ : Fin N => ν), Function.Injective s := by
  let μ := Measure.pi (fun _ : Fin N => ν)
  have hind := iIndepFun_pi (μ := fun _ : Fin N => ν) (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)
  have hpair (i j : Fin N) : ∀ᵐ s ∂μ, i ≠ j → s i ≠ s j := by
    by_cases hij : i = j
    · simp [hij]
    · have hp : ∀ᵐ x ∂ν.prod ν, x.1 ≠ x.2 := by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
        filter_upwards with x
        filter_upwards [ν.ae_ne x] with y hy using Ne.symm hy
      have he := (hind.indepFun hij).map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      change μ.map (fun s => (s i,s j)) = (μ.map (Function.eval i)).prod (μ.map (Function.eval j)) at he
      rw [(measurePreserving_eval _ i).map_eq,(measurePreserving_eval _ j).map_eq] at he
      rw [← he] at hp
      filter_upwards [ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable hp] with s hs using fun _ => hs
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hpair i))] with s hs
  exact fun i j he => by_contra fun h => hs i j h he

private lemma phi_prob {a b : ℝ} (hab : a < b) (i : Fin N) : IsProbabilityMeasure (phiWin a b i) := by
  let : Nonempty (Fin N) := ⟨i⟩
  let t := (a+b)/2
  let B (j : Fin N) := if j = i then Set.Ioo t b else Set.Ioo a t
  have hpos : 0 < volume (Set.univ.pi B) := by
    rw [volume_pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply ne_of_gt
    dsimp only [B]
    split <;> rw [Real.volume_Ioo,ENNReal.ofReal_pos] <;> dsimp [t] <;> linarith
  have hsub : Set.univ.pi B ⊆ sbar a b i := by
    intro s hs
    have hi : s i ∈ Set.Ioo t b := by simpa [B] using hs i (Set.mem_univ _)
    have hj (j) (h : j ≠ i) : s j ∈ Set.Ioo a t := by simpa [B,h] using hs j (Set.mem_univ _)
    refine ⟨fun j => ?_, le_antisymm (le_ciSup (Finite.bddAbove_range s) i) (ciSup_le fun j => ?_)⟩
    · by_cases h : j = i
      · subst j; exact ⟨lt_trans (by dsimp [t]; linarith) hi.1,hi.2⟩
      · exact ⟨(hj j h).1,(hj j h).2.trans (hi.1.trans hi.2)⟩
    · by_cases h : j = i
      · simp [h]
      · exact ((hj j h).2.trans hi.1).le
  have hfin : volume (sbar a b i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := volume (Set.univ.pi (fun _ : Fin N => Set.Ioo a b))) _ (measure_mono (fun s (h : s ∈ sbar a b i) j _ => h.1 j))
    simp [Real.volume_Ioo,volume_pi_pi]
  constructor
  simp [phiWin,Measure.smul_apply,ENNReal.inv_mul_cancel (hpos.trans_le (measure_mono hsub)).ne' hfin]

theorem solution {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (a b c p : ℝ) (hab : a < b)
    (hbc : b < c) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let U := uniformIoo a b
    let μ := Measure.pi (fun _ : Fin N => U)
    let ν := μ.map (fun s => Function.update s k c)
    let Ψ := ENNReal.ofReal (1-p) • μ + ENNReal.ofReal p • ν
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure Ψ ∧
    Ψ = Measure.pi (fun j => if j=k then ENNReal.ofReal (1-p) • U + ENNReal.ofReal p • Measure.dirac c else U) ∧
    (∀ᵐ s ∂ν, s k = c ∧ ∀ j ≠ k, s j ∈ Set.Ioo a b) ∧
    (∀ i : Fin N, ∀ᵐ s ∂phiWin a b i, s ∈ shat a b i) ∧
    (∫ s, secmax s ∂ν) = ∫ s, ⨆ j : {j : Fin N // j ≠ k}, s j ∂μ := by
  classical
  dsimp only
  let U := uniformIoo a b
  let μ := Measure.pi (fun _ : Fin N => U)
  let : IsProbabilityMeasure U := uniform_prob hab
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let T (s : Fin N → ℝ) := Function.update s k c
  have hT : Measurable T := measurable_pi_lambda _ fun j => by
    by_cases h : j=k
    · simpa [T,h] using (measurable_const (a := c) : Measurable (fun _ : Fin N → ℝ => c))
    · simpa [T,h] using (measurable_pi_apply (X := fun _ : Fin N => ℝ) j)
  let ν := μ.map T
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hT.aemeasurable
  let l := ENNReal.ofReal (1-p)
  let w := ENNReal.ofReal p
  have hw : l+w=1 := by rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp') hp]; simp
  have hΨ : IsProbabilityMeasure (l • μ+w • ν) := ⟨by simp [Measure.smul_apply,hw]⟩
  have hbox : ∀ᵐ s ∂μ, ∀ i, s i ∈ Set.Ioo a b := ae_all_iff.mpr fun i =>
    Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => U) (i := i) (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _)
  have hH : ∀ᵐ s ∂ν, s k = c ∧ ∀ j ≠ k, s j ∈ Set.Ioo a b := by
    apply (ae_map_iff hT.aemeasurable ?_).mpr
    · filter_upwards [hbox] with s hs
      exact ⟨Function.update_self _ _ _, fun j h => by simpa [T,h] using hs j⟩
    · simp only [Set.ofPred_and,Set.ofPred_forall]
      exact (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurable_pi_apply j) measurableSet_Ioo)
  refine ⟨hν,hΨ,?_,hH,?_,?_⟩
  · let f (j : Fin N) (x : ℝ) := if j=k then c else x
    have hf (j) : Measurable (f j) := by by_cases h : j=k <;> simp [f,h,measurable_id']
    have hνp : ν = Measure.pi (fun j => if j=k then Measure.dirac c else U) := by
      have hT' : T = fun s j => f j (s j) := by ext s j; by_cases h : j=k <;> simp [T,f,h]
      dsimp only [ν,μ]
      rw [hT',Measure.pi_map_pi (fun j => (hf j).aemeasurable)]
      congr 1; funext j
      by_cases h : j=k <;> simp [f,h]
    have inst (j : Fin N) : IsProbabilityMeasure (if j=k then ENNReal.ofReal (1-p) • uniformIoo a b + ENNReal.ofReal p • Measure.dirac c else uniformIoo a b) := by
      by_cases h : j=k
      · simp only [if_pos h]; constructor; simpa [Measure.smul_apply,measure_univ (μ := U)] using hw
      · simpa [h] using (inferInstance : IsProbabilityMeasure U)
    symm
    apply Measure.pi_eq
    intro B hB
    change (l • μ+w • ν) (Set.univ.pi B) = _
    simp only [Measure.add_apply,Measure.smul_apply,hνp,Measure.pi_pi,μ,smul_eq_mul]
    have prod (z : Measure ℝ) :
        (∏ j, (if j=k then z else U) (B j)) = z (B k) * ∏ j ∈ Finset.univ.erase k, U (B j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      simp only [if_pos rfl]
      congr 1
      exact Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
    rw [prod,prod,← Finset.mul_prod_erase Finset.univ (fun j => U (B j)) (Finset.mem_univ k)]
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,l,w]
    ring
  · intro i
    have hat : NullSingletonClass U := ⟨fun t => by simp [U,uniformIoo,Measure.smul_apply]⟩
    have hd := iid_distinct (N := N) U
    rw [← average_phiWin hN a b hab,ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (by simp)),ae_finsetSum_measure_iff] at hd
    have hs : ∀ᵐ s ∂phiWin a b i, s ∈ sbar a b i := Measure.ae_smul_measure (ae_restrict_mem (msbar _ _ _)) _
    filter_upwards [hs,hd i (Finset.mem_univ i)] with s h hI
    exact ⟨h.1,fun j hj => lt_of_le_of_ne ((le_ciSup (Finite.bddAbove_range s) j).trans_eq h.2.symm) (hI.ne hj)⟩
  · have hm : Measurable (@secmax N) := Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
    change (∫ s, secmax s ∂μ.map T) = _
    rw [integral_map hT.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hbox] with s hs
    let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨j,hj⟩ := exists_ne k
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨j,hj⟩⟩
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ k} => s j)
    have hmin := min_pair_le_secmax (T s) (j:Fin N) k j.2
    simp [T,Function.update_of_ne j.2,min_eq_left ((hs j).2.trans hbc).le] at hmin
    apply le_antisymm _ (hj ▸ hmin)
    apply (ciInf_le (Finite.bddBelow_range (fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, T s j)) k).trans
    apply ciSup_le
    intro l
    simpa [T,Function.update_of_ne l.2] using le_ciSup (Finite.bddAbove_range (fun j : {j : Fin N // j ≠ k} => s j)) l
