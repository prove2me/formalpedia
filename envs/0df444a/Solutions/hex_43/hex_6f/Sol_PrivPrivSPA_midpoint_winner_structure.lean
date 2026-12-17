-- Prove2me | solution 1 for PrivPrivSPA.midpoint_winner_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:47:49.020703+00:00
-- url     : https://prove2.me/submissions/467f9297-5b8a-40d7-b7e9-d1ef20fd0da1

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
import Theorems.hex_8a.hex_85.Thm_PrivPrivSPA_local_mean_kernel
import Theorems.hex_04.hex_4c.Thm_PrivPrivSPA_maximum_mean_and_dispersion
import Theorems.hex_84.hex_f5.Thm_PrivPrivSPA_modifiedPrior_eq_max_law
import Theorems.hex_7f.hex_03.Thm_PrivPrivSPA_average_phiWin
import Theorems.hex_aa.hex_15.Thm_PrivPrivSPA_uniform_ac_winner_signal
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

private lemma perm_prior (P : SymPrior N) (e : Equiv.Perm (Fin N)) :
    P.law.map (fun v => v ∘ e) = P.law := by
  classical
  have hm : Measurable (fun v : Fin N → ℝ => v ∘ e) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  unfold SymPrior.law
  rw [PMF.toMeasure_map _ _ hm]
  congr 1
  ext v
  rw [PMF.map_apply, tsum_eq_single (v ∘ e.symm)]
  · simp only [Function.comp_def,Equiv.symm_apply_apply,if_true]
    exact P.symm e.symm v
  · intro w hw
    rw [if_neg]
    intro hc
    apply hw
    subst v
    ext i
    simp
private lemma weight_perm (e : Equiv.Perm (Fin N)) (v : Fin N → ℝ) (i : Fin N) :
    tieWeight i (v ∘ e) = tieWeight (e i) v := by
  classical
  have hm : maxv (v ∘ e) = maxv v := e.iSup_comp
  have hc : numMax (v ∘ e) = numMax v := by
    unfold numMax
    apply Finset.card_bij (fun j _ => e j)
    · simp [hm]
    · intro _ _ _ _ h
      exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply _⟩
      simpa [hm] using hj
  simp [tieWeight,hm,hc]

private lemma weight_meas (i : Fin N) : Measurable (tieWeight i) := by
  classical
  have hm : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  have he (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) hm
  have hc : Measurable (fun v : Fin N → ℝ => (numMax v : ℝ≥0∞)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (he j) measurable_const measurable_const
  exact hc.inv.ite (he i) measurable_const

private lemma weight_total [Nonempty (Fin N)] (v : Fin N → ℝ) : ∑ i, tieWeight i v = 1 := by
  classical
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := v)
  have hn : numMax v ≠ 0 := (Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩).ne'
  simp only [tieWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)

private lemma weight_mass (P : SymPrior N) (i : Fin N) :
    ∫⁻ v, tieWeight i v ∂P.law = (N : ℝ≥0∞)⁻¹ := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  let : IsProbabilityMeasure P.law := by unfold SymPrior.law; infer_instance
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt i.pos)
  have he (j : Fin N) : ∫⁻ v, tieWeight j v ∂P.law = ∫⁻ v, tieWeight i v ∂P.law := by
    let e := Equiv.swap i j
    have h := lintegral_map (weight_meas i) (measurable_pi_lambda _ (fun k : Fin N => measurable_pi_apply (e k)))
      (μ := P.law)
    rw [show (fun (a : Fin N → ℝ) k => a (e k)) = (fun a => a ∘ e) from rfl, perm_prior] at h
    change _ = ∫⁻ v, tieWeight i (v ∘ e) ∂P.law at h
    simpa only [weight_perm, e, Equiv.swap_apply_left] using h.symm
  have hsum : (N : ℝ≥0∞) * (∫⁻ v, tieWeight i v ∂P.law) = 1 := by
    calc
      _ = ∑ j : Fin N, ∫⁻ v, tieWeight j v ∂P.law := by simp [he]
      _ = ∫⁻ v, ∑ j, tieWeight j v ∂P.law := (lintegral_finsetSum _ fun j _ => weight_meas j).symm
      _ = _ := by simp [weight_total]
  calc
    _ = (N : ℝ≥0∞)⁻¹ * (N * ∫⁻ v, tieWeight i v ∂P.law) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hn (by simp),one_mul]
    _ = _ := by rw [hsum,mul_one]


private lemma tie_prob (P : SymPrior N) (i : Fin N) : IsProbabilityMeasure (tieWeightedLaw P i) := by
  constructor
  simp [tieWeightedLaw,Measure.smul_apply,withDensity_apply,weight_mass,ENNReal.mul_inv_cancel,
    show (N:ℝ≥0∞) ≠ 0 by exact_mod_cast (Nat.ne_of_gt i.pos)]
private lemma tie_ae (P : SymPrior N) (i : Fin N) :
    ∀ᵐ v ∂tieWeightedLaw P i, v i = maxv v ∧ v ∈ P.pmf.support := by
  classical
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (weight_meas i)).mpr
  have h : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  filter_upwards [h] with v hv hn
  exact ⟨by by_contra h; simp [tieWeight,h] at hn,hv⟩

private lemma sbar_meas (a b : ℝ) (i : Fin N) : MeasurableSet (sbar a b i) := by
  unfold sbar
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
    (measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j))
private lemma phi_transport {a b a' b' : ℝ} (i j : Fin N)
    (T : (Fin N → ℝ) → (Fin N → ℝ)) (hT : MeasurePreserving T)
    (hpre : T ⁻¹' sbar a' b' j = sbar a b i) :
    (phiWin a b i).map T = phiWin a' b' j := by
  unfold phiWin
  rw [Measure.map_smul,← hpre,← Measure.restrict_map hT.measurable (sbar_meas _ _ _),
    hT.map_eq,hT.measure_preimage (sbar_meas _ _ _).nullMeasurableSet]

private lemma phi_perm (a b : ℝ) (e : Equiv.Perm (Fin N)) (i : Fin N) :
    (phiWin a b (e i)).map (fun s => s ∘ e) = phiWin a b i := by
  have hmap : MeasurePreserving (fun s : Fin N → ℝ => s ∘ e) := by
    have H := measurePreserving_piCongrLeft (α := fun _ : Fin N => ℝ) (fun _ => (volume : Measure ℝ)) e.symm
    convert H using 1
    · funext s k
      simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => ℝ) e.symm s (e k)).symm
    · rfl
    · rfl
  apply phi_transport _ _ _ hmap
  ext s
  change ((∀ k, s (e k) ∈ Set.Ioo a b) ∧ s (e i) = maxv (s ∘ e)) ↔ _
  rw [show maxv (s ∘ e) = maxv s from e.iSup_comp]
  exact and_congr_left fun _ => (e.surjective.forall (p := fun k => s k ∈ Set.Ioo a b)).symm

private lemma sec_perm (e : Equiv.Perm (Fin N)) (s : Fin N → ℝ) :
    secmax (s ∘ e) = secmax s := by
  unfold secmax
  calc
    _ = ⨅ k, ⨆ j : {j : Fin N // j ≠ e k}, s j := by
      congr 1
      funext k
      let E : {j : Fin N // j ≠ k} ≃ {j : Fin N // j ≠ e k} :=
        ⟨fun j => ⟨e j,e.injective.ne j.2⟩,fun j => ⟨e.symm j,fun h => j.2 (e.symm_apply_eq.mp h)⟩,
        fun j => by ext; simp,fun j => by ext; simp⟩
      exact E.iSup_comp (g := fun j : {j : Fin N // j ≠ e k} => s j)
    _ = _ := e.iInf_comp (g := fun k : Fin N => ⨆ j : {j : Fin N // j ≠ k}, s j)

private lemma sec_shift (hN : 2 ≤ N) (a : ℝ) (s : Fin N → ℝ) :
    secmax (fun i => a + s i) = a + secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have rem (k : Fin N) : (⨆ j : {j : Fin N // j ≠ k}, a + s j) = a + ⨆ j : {j : Fin N // j ≠ k}, s j := by
    obtain ⟨j,hj⟩ := exists_ne k
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨j,hj⟩⟩
    exact ((OrderIso.addLeft a).map_ciSup (Finite.bddAbove_range (fun j : {j : Fin N // j ≠ k} => s j))).symm
  simp only [secmax,rem]
  exact ((OrderIso.addLeft a).map_ciInf (Finite.bddBelow_range _)).symm

private lemma phi_translate (i : Fin N) (L a : ℝ) :
    (phiWin 0 L i).map (fun s j => a + s j) = phiWin a (a+L) i := by
  let : Nonempty (Fin N) := ⟨i⟩
  apply phi_transport _ _ _ (measurePreserving_add_left volume (fun _ => a))
  ext s
  have hm : maxv (fun j => a + s j) = a + maxv s :=
    ((OrderIso.addLeft a).map_ciSup (Finite.bddAbove_range s)).symm
  change ((∀ j, a + s j ∈ Set.Ioo a (a+L)) ∧ a + s i = maxv (fun j => a + s j)) ↔ _
  rw [hm]
  simp [sbar,Set.mem_Ioo]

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

private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

private noncomputable def mid (s : Fin N → ℝ) := (secmax s + maxv s)/2
private lemma mid_meas : Measurable (@mid N) := by
  have h : Measurable (@secmax N) := Measurable.iInf fun k => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
  have hm : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  exact (h.add hm).div_const 2
private lemma mid_bounds (hN : 2 ≤ N) {a b : ℝ} {i : Fin N} {s : Fin N → ℝ} (h : s ∈ sbar a b i) :
    mid s ∈ Set.Icc a b := by
  obtain ⟨j,hj⟩ := price_member hN s
  simp only [mid,← hj,← h.2]
  exact ⟨by linarith [(h.1 j).1,(h.1 i).1],by linarith [(h.1 j).2,(h.1 i).2]⟩
private lemma mid_shift (hN : 2 ≤ N) (a : ℝ) (s : Fin N → ℝ) :
    mid (fun j => a+s j) = a+mid s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hm : maxv (fun j => a + s j) = a + maxv s :=
    ((OrderIso.addLeft a).map_ciSup (Finite.bddAbove_range s)).symm
  simp only [mid,sec_shift hN,hm]
  ring
private lemma mid_translate {N : ℕ} (hN : 2 ≤ N) (L : ℝ) (hL : 0 < L) :
    ∃ r ∈ Set.Icc 0 L, ∀ (a : ℝ) (i : Fin N),
      ∫ s, mid s ∂phiWin a (a+L) i = a+r := by
  let k : Fin N := ⟨0,by omega⟩
  let r := ∫ s, mid s ∂phiWin 0 L k
  have hm : Measurable (@mid N) := mid_meas
  have hb (i : Fin N) : ∀ᵐ s ∂phiWin 0 L i, mid s ∈ Set.Icc (0:ℝ) L := by
    have H : ∀ᵐ s ∂phiWin 0 L i, s ∈ sbar 0 L i := Measure.ae_smul_measure (ae_restrict_mem (sbar_meas _ _ _)) _
    filter_upwards [H] with s h
    exact mid_bounds hN h
  have hp (i : Fin N) : IsProbabilityMeasure (phiWin 0 L i) := phi_prob hL i
  have hi (i : Fin N) : Integrable mid (phiWin 0 L i) := (integrable_const L).mono' hm.aestronglyMeasurable
    ((hb i).mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hr : r ≤ L := by
    simpa [r] using integral_mono_ae (hi k) (integrable_const (μ := phiWin 0 L k) L) ((hb k).mono fun _ h => h.2)
  refine ⟨r,⟨integral_nonneg_of_ae ((hb k).mono fun _ h => h.1),hr⟩,?_⟩
  intro a i
  have he : ∫ s, mid s ∂phiWin 0 L i = r := by
    let e := Equiv.swap i k
    rw [← phi_perm 0 L e i,integral_map (φ := fun s : Fin N → ℝ => s ∘ e) (measurable_pi_lambda _ (fun j => measurable_pi_apply (e j))).aemeasurable hm.aestronglyMeasurable]
    simp only [mid,sec_perm,show ∀ s : Fin N → ℝ, maxv (s ∘ e) = maxv s from fun s => e.iSup_comp,e,Equiv.swap_apply_left,r]
  rw [← phi_translate i L a,integral_map (φ := fun s : Fin N → ℝ => fun j => a + s j) (measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)).aemeasurable hm.aestronglyMeasurable]
  simp only [mid_shift hN]
  rw [integral_add (integrable_const _) (hi i),integral_const,he]
  simp

private lemma mid_kernels {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, P.welMax-ε ≤ a ∧ 0 ≤ a ∧ a < b ∧ b ≤ P.vbar ∧ ∀ i : Fin N,
      (tieWeightedLaw P i) {v | b ≤ v i} ≠ 0 ∧
      ∃ K : Kernel (Fin N → ℝ) (Fin N → ℝ), IsMarkovKernel K ∧
        K ∘ₘ phiWin a b i = tieWeightedLaw P i ∧
        (∀ s, tieWeightedLaw P i ≪ K s ∧ K s ≪ tieWeightedLaw P i) ∧
        ∀ᵐ s ∂phiWin a b i, interim K s i = mid s := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let m := P.welMax
  let D := ∫ v, (maxv v-m)*maxv v ∂P.law
  obtain ⟨hm,hmbar,⟨w,hw,hwm⟩,hD⟩ := maximum_mean_and_dispersion hN P hP
  change 0 < m at hm
  change m < maxv w at hwm
  change 0 < D at hD
  let L := min (min ε (m/2)) (min ((maxv w-m)/2) (D/4))
  have hL : 0 < L := lt_min (lt_min hε (by positivity)) (lt_min (by linarith) (by positivity))
  have hLm : L ≤ m/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hLε : L ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hLw : L ≤ (maxv w-m)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hLD : L ≤ D/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r,⟨hr0,hrL⟩,hr⟩ := mid_translate hN L hL
  let a := m-r
  let b := a+L
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [b]; linarith
  have hbw : b ≤ maxv w := by dsimp [a,b]; linarith
  have hwbar : maxv w ≤ P.vbar := by
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := w)
    exact hj.ge.trans (P.vbar_isGreatest.2 (P.support_subset _ hw j))
  refine ⟨a,b,show m-ε ≤ a by dsimp [a]; linarith,ha,hab,hbw.trans hwbar,?_⟩
  intro i
  let μ := tieWeightedLaw P i
  let ν := phiWin a b i
  let : IsProbabilityMeasure μ := tie_prob P i
  let : IsProbabilityMeasure ν := phi_prob hab i
  let g (v : Fin N → ℝ) := v i
  have hg : Measurable g := measurable_pi_apply i
  have hmM : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  have hmap : μ.map g = P.law.map maxv := modifiedPrior_eq_max_law hN P i
  have tail : μ {v | b ≤ v i} ≠ 0 := by
    intro hz
    have he := congrArg (fun (z : Measure ℝ) => z (Set.Ici b)) hmap
    rw [Measure.map_apply hg measurableSet_Ici,Measure.map_apply hmM measurableSet_Ici] at he
    have hd : P.law {w} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hbw) (he.symm.trans hz)
    exact hw ((P.pmf.toMeasure_apply_singleton w (measurableSet_singleton w)).symm.trans hd)
  refine ⟨tail,?_⟩
  have transfer (f : ℝ → ℝ) (hf : Measurable f) :
      ∫ v, f (g v) ∂μ = ∫ v, f (maxv v) ∂P.law := by
    rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable,hmap,integral_map hmM.aemeasurable hf.aestronglyMeasurable]
  have meanG : ∫ v, g v ∂μ = m := transfer id measurable_id
  have dispG : ∫ v, (g v-m)*g v ∂μ = D := transfer _ ((measurable_id.sub measurable_const).mul measurable_id)
  have gb : ∀ᵐ v ∂μ, g v ∈ Set.Icc (0:ℝ) 1 := (tie_ae P i).mono fun v hv => P.V_subset (P.support_subset _ hv.2 i)
  have hs : Measurable (@mid N) := mid_meas
  let q (s : Fin N → ℝ) := max a (min (mid s) b)
  have hq : Measurable q := measurable_const.max (hs.min measurable_const)
  have hqb (s) : q s ∈ Set.Icc a b := ⟨le_max_left _ _,max_le hab.le (min_le_right _ _)⟩
  have hae : ∀ᵐ s ∂ν, q s = mid s := by
    have H : ∀ᵐ s ∂ν, s ∈ sbar a b i := Measure.ae_smul_measure (ae_restrict_mem (sbar_meas _ _ _)) _
    filter_upwards [H] with s h
    obtain ⟨hl,hh⟩ := mid_bounds hN h
    simp only [q,min_eq_left hh,max_eq_right hl]
  have hqi : Integrable q ν := (integrable_const b).mono' hq.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => (Real.norm_of_nonneg (ha.trans (hqb s).1)).trans_le (hqb s).2)
  have hqm : ∫ s, q s ∂ν = m := by
    rw [integral_congr_ae hae]
    exact (hr a i).trans (by dsimp [a]; ring)
  let u (s : Fin N → ℝ) := (q s-m)/D
  have hub (s) : |u s| ≤ 1/2 := by
    rw [abs_le]
    obtain ⟨hl,hh⟩ := hqb s
    dsimp [b,a] at hl hh
    exact ⟨(le_div_iff₀ hD).mpr (by linarith),(div_le_iff₀ hD).mpr (by linarith)⟩
  have hum : ∫ s, u s ∂ν = 0 := by
    simp only [u,integral_div,integral_sub hqi (integrable_const m),hqm,integral_const,probReal_univ,one_smul,sub_self,zero_div]
  obtain ⟨K,hK,hKμ,hKs⟩ := local_mean_kernel μ ν g hg gb m meanG u ((hq.sub measurable_const).div_const D) hub hum
  refine ⟨K,hK,hKμ,fun s => (hKs s).1,?_⟩
  filter_upwards [hae] with s hs'
  change ∫ v, g v ∂K s = _
  rw [(hKs s).2,dispG,show u s = (q s-m)/D from rfl,div_mul_cancel₀ _ hD.ne',hs']
  ring

private lemma local_joint (P : SymPrior N) {a b : ℝ} (hab : a < b) (i : Fin N)
    (K : Kernel (Fin N → ℝ) (Fin N → ℝ)) [IsMarkovKernel K]
    (hμ : K ∘ₘ phiWin a b i = tieWeightedLaw P i)
    (he : ∀ s, tieWeightedLaw P i ≪ K s ∧ K s ≪ tieWeightedLaw P i)
    (hm : ∀ᵐ s ∂phiWin a b i, interim K s i = mid s) :
    ∃ (ρ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) (_ : IsProbabilityMeasure ρ),
      ρ = ((phiWin a b i) ⊗ₘ K).map Prod.swap ∧
      ρ (winSet i ×ˢ sbar a b i)ᶜ = 0 ∧ ρ.map Prod.fst = tieWeightedLaw P i ∧
      ρ.map Prod.snd = phiWin a b i ∧
      (∀ᵐ s ∂phiWin a b i, interim (postOf ρ) s i = mid s) ∧
      (∀ᵐ s ∂phiWin a b i, s ∈ shat a b i →
        ∀ j, WDAt (postOf ρ s) s j ∧ (s j = maxv s → interim (postOf ρ) s j = mid s)) := by
  let ν := phiWin a b i
  let : IsProbabilityMeasure ν := phi_prob hab i
  let ρ := (ν ⊗ₘ K).map Prod.swap
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  refine ⟨ρ,this,rfl,?_,?_,?_,?_,?_⟩
  · have h1 : ∀ᵐ s ∂ν, s ∈ sbar a b i := Measure.ae_smul_measure (ae_restrict_mem (sbar_meas _ _ _)) _
    have h2 : ∀ s, ∀ᵐ v ∂K s, v ∈ winSet i := fun s => Measure.AbsolutelyContinuous.ae_le (he s).2 ((tie_ae P i).mono fun v hv => hv.1)
    have hms : MeasurableSet (winSet i) := measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j)
    have hmss := hms.prod (sbar_meas a b i)
    apply ae_iff.mp
    apply (ae_map_iff measurable_swap.aemeasurable hmss).mpr
    apply (Measure.ae_compProd_iff (measurable_swap hmss)).mpr
    filter_upwards [h1] with s hs
    filter_upwards [h2 s] with v hv using ⟨hv,hs⟩
  · rw [show ρ.map Prod.fst = (ν ⊗ₘ K).snd from Measure.fst_map_swap,Measure.snd_compProd]
    exact hμ
  · exact Measure.snd_map_swap.trans (Measure.fst_compProd ν K)
  all_goals
    have hpost : postOf ρ =ᵐ[ν] K := by
      unfold postOf
      have hs : ρ.map Prod.swap = ν ⊗ₘ K := by
        simp [ρ,Measure.map_map measurable_swap measurable_swap,Function.comp_def]
      simp only [hs]
      exact condKernel_compProd _ _
  · filter_upwards [hpost,hm] with s hs h
    simpa only [interim,hs] using h
  · filter_upwards [hpost,hm] with s hs h
    intro htop j
    simp only [interim,hs]
    have heq (hj : s j = maxv s) : j = i := by
      by_contra hn
      exact (htop.2 j hn).not_ge (hj.ge.trans' (le_ciSup (Finite.bddAbove_range s) i))
    constructor
    · intro hj
      have hj' := heq hj
      subst j
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [Measure.AbsolutelyContinuous.ae_le (he s).2 (tie_ae P i)] with v hv using not_lt.mpr hv.1.ge
    · intro hj
      exact heq hj ▸ h


private lemma own_zero_joint (P : SymPrior N) (I : RealInfo P) (i : Fin N) (b : ℝ) :
    ∀ᵐ p ∂I.π, I.ownPosterior i (p.2 i) (Set.Ici b) = 0 → p.1 i < b := by
  let f (p : (Fin N → ℝ) × (Fin N → ℝ)) := (p.2 i,p.1 i)
  have hf : Measurable f := ((measurable_pi_apply i).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst)
  let μ := I.π.map f
  let κ := I.ownPosterior i
  have : IsMarkovKernel κ := by dsimp [κ,InfoStructure.ownPosterior]; infer_instance
  have hκ : Measurable (fun t => κ t (Set.Ici b)) := Kernel.measurable_coe _ measurableSet_Ici
  have hm : MeasurableSet {p : ℝ × ℝ | κ p.1 (Set.Ici b) = 0 → p.2 < b} := by
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact ((measurableSet_eq_fun (hκ.comp measurable_fst) measurable_const).compl.union
      (measurableSet_lt measurable_snd measurable_const))
  have H : ∀ᵐ p ∂μ, κ p.1 (Set.Ici b) = 0 → p.2 < b := by
    have he : μ.fst ⊗ₘ κ = μ := Measure.disintegrate μ μ.condKernel
    rw [← he]
    apply (Measure.ae_compProd_iff hm).mpr
    filter_upwards with t
    by_cases h : κ t (Set.Ici b) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx using fun _ => lt_of_not_ge hx
    · filter_upwards with x using fun hz => (h hz).elim
  exact ae_of_ae_map hf.aemeasurable H

private lemma bid_restricted_of_local (P : SymPrior N) (I : RealInfo P) (i : Fin N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ P.vbar) (hmarg : I.sigMarg i = uniformIoo a b)
    (K : Kernel (Fin N → ℝ) (Fin N → ℝ)) [IsMarkovKernel K]
    (hdom : ((phiWin a b i ⊗ₘ K).map Prod.swap) ≪ I.π)
    (htail : ∀ s, K s {v | b ≤ v i} ≠ 0) :
    I.BidRestricted i (truthful N P.vbar i) := by
  let ν := phiWin a b i
  let : IsProbabilityMeasure ν := phi_prob hab i
  let A := {t | I.ownPosterior i t (Set.Ici b) = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (Kernel.measurable_coe _ measurableSet_Ici) measurable_const
  have hgood := Measure.AbsolutelyContinuous.ae_le hdom (own_zero_joint P I i b)
  have H : ∀ᵐ sv ∂ν ⊗ₘ K, sv.1 i ∈ A → sv.2 i < b := ae_of_ae_map measurable_swap.aemeasurable hgood
  have hm : MeasurableSet {sv : (Fin N → ℝ) × (Fin N → ℝ) | sv.1 i ∈ A → sv.2 i < b} := by
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact ((measurable_fst ((measurable_pi_apply (X := fun _ : Fin N => ℝ) i) hA)).compl.union
      (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const))
  have haen : ∀ᵐ s ∂ν, s i ∉ A := by
    filter_upwards [(Measure.ae_compProd_iff hm).mp H] with s hs
    intro h
    apply htail s
    exact measure_eq_zero_iff_ae_notMem.mpr (hs.mono fun v hv => not_le.mpr (hv h))
  have Hm : ∀ᵐ t ∂ν.map (Function.eval i), t ∉ A :=
    (ae_map_iff (measurable_pi_apply i).aemeasurable hA.compl).mpr haen
  have hT := Measure.AbsolutelyContinuous.ae_le (uniform_ac_winner_signal a b hab i) Hm
  unfold InfoStructure.BidRestricted
  rw [hmarg]
  have hbounds : ∀ᵐ t ∂uniformIoo a b, t ∈ Set.Ioo a b :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  filter_upwards [hT,hbounds] with t ht htb
  have hpos : I.ownPosterior i t (Set.Ici t) ≠ 0 := fun hz => ht (measure_mono_null (Set.Ici_subset_Ici.mpr htb.2.le) hz)
  simp [truthful,Kernel.deterministic_apply,Measure.dirac_apply,min_eq_left (htb.2.le.trans hb),
    max_eq_right (ha.trans htb.1.le),hpos]


open MeasureTheory.Measure
private lemma uniform_prob {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (uniformIoo a b) := by
  constructor
  simp [uniformIoo,Real.volume_Ioo,ENNReal.inv_mul_cancel,ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)]
private lemma msbar (a b : ℝ) (i : Fin N) : MeasurableSet (sbar a b i) := by
  unfold sbar
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
    (measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j))
private lemma uniform_product (a b : ℝ) (hab : a < b) :
    Measure.pi (fun _ : Fin N => uniformIoo a b) =
      ((ENNReal.ofReal (b-a))⁻¹ ^ N) • (volume : Measure (Fin N → ℝ)).restrict
        (Set.univ.pi (fun _ => Set.Ioo a b)) := by
  let : IsProbabilityMeasure (uniformIoo a b) := uniform_prob hab
  rw [volume_pi,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  simp [Measure.smul_apply,Measure.pi_pi,uniformIoo,Finset.prod_mul_distrib]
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

private lemma mid_mix {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ P.vbar) (ρ : Fin N → Measure ((Fin N → ℝ) × (Fin N → ℝ)))
    [∀ i, IsProbabilityMeasure (ρ i)]
    (hsupp : ∀ i, ρ i (winSet i ×ˢ sbar a b i)ᶜ = 0)
    (h1 : ∀ i, (ρ i).map Prod.fst = tieWeightedLaw P i)
    (h2 : ∀ i, (ρ i).map Prod.snd = phiWin a b i)
    (h3 : ∀ i, ∀ᵐ s ∂(phiWin a b i), interim (postOf (ρ i)) s i = mid s) :
    ∃ I : RealInfo P, I.π = (N : ENNReal)⁻¹ • ∑ i, ρ i ∧
      I.IsPrivatePrivate ∧ (∀ i, I.sigMarg i = uniformIoo a b) ∧
      (∀ᵐ s ∂I.sigLaw, ∀ i, s ∈ shat a b i →
        ∀ j, WDAt (postOf I.π s) s j ∧ (s j = maxv s → ∫ v, v j ∂postOf I.π s = mid s)) ∧
      ((∀ (ξ : Equiv.Perm (Fin N)) (i : Fin N),
          (ρ i).map (fun p => (p.1 ∘ ξ, p.2 ∘ ξ)) = ρ (ξ⁻¹ i)) → IsSymPP I.π a b) := by
  classical
  let c := (N : ℝ≥0∞)⁻¹
  have hn : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  let π := c • ∑ i, ρ i
  have hπ : IsProbabilityMeasure π := by
    constructor
    simp [π,c,Measure.finsetSum_apply,Measure.smul_apply,ENNReal.inv_mul_cancel hn (by simp)]
  have hmap {X : Type} [MeasurableSpace X] {f : (Fin N → ℝ) × (Fin N → ℝ) → X} (hf : Measurable f) :
      π.map f = c • ∑ i, (ρ i).map f := by dsimp only [π]; rw [Measure.map_smul,Measure.map_finset_sum hf.aemeasurable]
  let I : RealInfo P := ⟨π,hπ,by rw [hmap measurable_fst]; simpa only [h1] using average_tieWeightedLaw hN P⟩
  let ν := uniformIoo a b
  let μ := Measure.pi (fun _ : Fin N => ν)
  have : IsProbabilityMeasure ν := uniform_prob hab
  have : NullSingletonClass ν := ⟨fun x => by simp [ν,uniformIoo,Measure.smul_apply]⟩
  have hmix : I.sigLaw = c • ∑ i : Fin N, phiWin a b i := by
    change π.map Prod.snd = _
    rw [hmap measurable_snd]
    simp only [h2]
  have hμ : I.sigLaw = μ := hmix.trans (average_phiWin hN a b hab)
  have hmarg (i : Fin N) : I.sigMarg i = ν := by
    change π.map (Function.eval i ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd]
    change I.sigLaw.map _ = _
    rw [hμ,(measurePreserving_eval _ i).map_eq]
  have hPP : I.IsPrivatePrivate := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((measurable_pi_apply i).comp measurable_snd).aemeasurable)).mpr
    change I.sigLaw = Measure.pi (fun i => I.sigMarg i)
    simpa only [hmarg] using hμ
  refine ⟨I,rfl,hPP,hmarg,?_,?_⟩
  · have hmS (i : Fin N) : MeasurableSet (shat a b i) := by
      unfold shat IsUniqueTop
      simp only [Set.ofPred_and,Set.ofPred_forall]
      exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
    have distinct : ∀ᵐ s ∂I.sigLaw, Function.Injective s := hμ ▸ iid_distinct ν
    rw [hmix,ae_ennreal_smul_measure_iff hc,ae_finsetSum_measure_iff] at distinct
    have cell (i : Fin N) : ∀ᵐ s ∂phiWin a b i, s ∈ shat a b i := by
      have ha : ∀ᵐ s ∂phiWin a b i, s ∈ sbar a b i := by
        apply ae_smul_measure
        exact ae_restrict_mem (msbar a b i)
      filter_upwards [ha,distinct i (Finset.mem_univ _)] with s hs hd
      exact ⟨hs.1,fun j hj => lt_of_le_of_ne ((le_ciSup (Finite.bddAbove_range s) j).trans_eq hs.2.symm) (hd.ne hj)⟩
    have mk (i : Fin N) : IsMarkovKernel (postOf (ρ i)) := by unfold postOf; infer_instance
    let K := ∑ i, Kernel.piecewise (hmS i) (postOf (ρ i)) 0
    have hKF (t : Finset (Fin N)) : IsFiniteKernel (∑ i ∈ t, Kernel.piecewise (hmS i) (postOf (ρ i)) 0) := by
      induction t using Finset.induction_on with
      | empty => simp; infer_instance
      | insert k t hk ih =>
        rw [Finset.sum_insert hk]
        infer_instance
    have : IsFiniteKernel K := hKF _
    have hK (i : Fin N) {s} (hs : s ∈ shat a b i) : K s = postOf (ρ i) s := by
      dsimp only [K]
      rw [Kernel.finsetSum_apply,Finset.sum_eq_single i]
      · simp [Kernel.piecewise_apply,hs]
      · intro j _ hj
        have hj' : s ∉ shat a b j := fun h => (hs.2 j hj).not_gt (h.2 i hj.symm)
        simp [Kernel.piecewise_apply,hj']
      · simp
    have hfst (i : Fin N) : ((ρ i).map Prod.swap).fst = phiWin a b i := by
      rw [Measure.fst,Measure.map_map measurable_fst measurable_swap]
      exact h2 i
    have hiK (i : Fin N) : phiWin a b i ⊗ₘ K = (ρ i).map Prod.swap := by
      have H := Measure.compProd_congr (μ := phiWin a b i) (κ := K) (η := postOf (ρ i))
        ((cell i).mono fun s hs => hK i hs)
      rw [H,← hfst,postOf,Measure.disintegrate]
    have hfstI : (π.map Prod.swap).fst = I.sigLaw := by
      rw [Measure.fst,Measure.map_map measurable_fst measurable_swap]
      rfl
    have hfin (i : Fin N) : IsProbabilityMeasure (phiWin a b i) := h2 i ▸
      Measure.isProbabilityMeasure_map (μ := ρ i) measurable_snd.aemeasurable
    have hKI : I.sigLaw ⊗ₘ K = π.map Prod.swap := by
      rw [hmix, ← Measure.sum_fintype, Measure.compProd_smul_left, Measure.compProd_sum_left,
        Measure.sum_fintype,hmap measurable_swap]
      simp only [hiK]
    have hpost := eq_condKernel_of_measure_eq_compProd (ρ := π.map Prod.swap) K
      (by rw [hfstI,hKI])
    rw [hfstI] at hpost
    change ∀ᵐ s ∂I.sigLaw, K s = postOf I.π s at hpost
    have hloc (i : Fin N) : ∀ᵐ s ∂phiWin a b i, ∀ᵐ v ∂postOf (ρ i) s, v i = maxv v := by
      apply Measure.ae_ae_of_ae_compProd (p := fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.2 i = maxv z.2)
      rw [← hfst,postOf,Measure.disintegrate]
      apply (ae_map_iff measurable_swap.aemeasurable (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
        ((Measurable.iSup (fun j : Fin N => measurable_pi_apply (X := fun _ : Fin N => ℝ) j)).comp measurable_snd))).mpr
      filter_upwards [show ∀ᵐ p ∂ρ i, p ∈ winSet i ×ˢ sbar a b i from ae_iff.mpr (hsupp i)] with p hp using hp.1
    have hh : ∀ᵐ s ∂I.sigLaw, ∀ i, s ∈ shat a b i →
        ∀ j, WDAt (K s) s j ∧ (s j = maxv s → ∫ v, v j ∂K s = mid s) := by
      rw [hmix,ae_ennreal_smul_measure_iff hc,ae_finsetSum_measure_iff]
      intro k _
      filter_upwards [cell k,hloc k,h3 k] with s hk hv hmean
      intro i hi j
      rw [hK k hk]
      constructor
      · intro hj
        have he : j = k := by
          by_contra h
          exact (hk.2 j h).not_ge (hj.ge.trans' (le_ciSup (Finite.bddAbove_range s) k))
        subst j
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hv] with v h using not_lt.mpr h.ge
      · intro hj
        have he : j = k := by
          by_contra h
          exact (hk.2 j h).not_ge (hj.ge.trans' (le_ciSup (Finite.bddAbove_range s) k))
        subst j
        exact hmean
    filter_upwards [hpost,hh] with s hs h using hs ▸ h
  · intro heq
    refine ⟨hab,hPP,hmarg,?_⟩
    intro e
    change π.map _ = π
    have hf : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => (p.1 ∘ e,p.2 ∘ e)) :=
      (measurable_pi_lambda _ fun j => (measurable_pi_apply (e j)).comp measurable_fst).prodMk
        (measurable_pi_lambda _ fun j => (measurable_pi_apply (e j)).comp measurable_snd)
    rw [hmap hf]
    simp only [heq,π]
    exact congrArg (c • ·) (Equiv.sum_comp e.symm ρ)

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (a b : ℝ) (I : RealInfo P), P.welMax-ε ≤ a ∧ 0 ≤ a ∧ a < b ∧ b ≤ P.vbar ∧
      I.IsPrivatePrivate ∧ (∀ i, I.sigMarg i = uniformIoo a b) ∧
      (∀ i, I.BidRestricted i (truthful N P.vbar i)) ∧ WinnerDominanceUniqueTop I ∧
      ∀ᵐ s ∂I.sigLaw, ∀ i, IsUniqueTop s i → interim (postOf I.π) s i = (secmax s + maxv s)/2 := by
  classical
  obtain ⟨a,b,hεa,ha,hab,hb,H⟩ := mid_kernels hN P hP ε hε
  choose tail K hK hμ he hm using H
  choose ρ hp hρ hsupp hfst hsnd hmean hcell using fun i => local_joint P hab i (K i) (hμ i) (he i) (hm i)
  obtain ⟨I,hπ,hPP,hmarg,hcell',_⟩ := mid_mix hN P a b ha hab hb ρ hsupp hfst hsnd hmean
  have hbds (i : Fin N) : ∀ᵐ t ∂I.sigMarg i, t ∈ Set.Ioo a b := by
    rw [hmarg]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  have hbox : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Ioo a b := by
    apply ae_all_iff.mpr
    intro i
    have hj : I.sigLaw.map (Function.eval i) = I.sigMarg i := by
      rw [InfoStructure.sigLaw,Measure.map_map (measurable_pi_apply i) measurable_snd]; rfl
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (hj ▸ hbds i)
  have adm (i : Fin N) : I.BidRestricted i (truthful N P.vbar i) := by
    apply bid_restricted_of_local P I i ha hab hb (hmarg i) (K i)
    · rw [← hρ i,hπ]
      apply Measure.AbsolutelyContinuous.mk
      intro t ht hz
      rw [Measure.smul_apply,Measure.finsetSum_apply] at hz
      have hZ := (mul_eq_zero.mp hz).resolve_left (ENNReal.inv_ne_zero.mpr (by simp))
      exact (Finset.sum_eq_zero_iff.mp hZ) i (Finset.mem_univ _)
    · intro s hz
      exact tail i ((he i s).1 hz)
  refine ⟨a,b,I,hεa,ha,hab,hb,hPP,hmarg,adm,?_,?_⟩
  · filter_upwards [hcell',hbox] with s hs hb i hi using (hs i ⟨hb,hi⟩ i).1
  · filter_upwards [hcell',hbox] with s hs hb i hi
    apply (hs i ⟨hb,hi⟩ i).2
    let : Nonempty (Fin N) := ⟨i⟩
    exact le_antisymm (le_ciSup (Finite.bddAbove_range s) i) (ciSup_le fun j => by
      by_cases h : j=i
      · simp [h]
      · exact (hi j h).le)
