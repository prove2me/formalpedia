-- Prove2me | solution 1 for ProphetLDP.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:45.737055+00:00
-- url     : https://prove2.me/submissions/0268178e-1cf7-465e-8670-57b066f103d3

import Theorems.hex_e3.hex_3b.Thm_ProphetLDP_Xq_private_value
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
import Definitions.hex_fa.hex_b4.Def_ProphetLDP_twoPoint
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Theorems.hex_bf.hex_23.Thm_ProphetLDP_firstTrue_isStoppingRule

open MeasureTheory ProbabilityTheory Filter Topology ProphetLDP
open scoped NNReal ENNReal

private noncomputable def bit (x : ℝ≥0) : Bool := decide (x ≠ 0)
private lemma bit_meas : Measurable bit := by
  apply measurable_to_bool
  have he : bit ⁻¹' {true} = ({0} : Set ℝ≥0)ᶜ := by ext x; simp [bit]
  rw [he]; measurability

private abbrev Pair := ℝ≥0

private noncomputable def pay : {n : ℕ} → (Fin n → Pair) → ℝ≥0∞
  | 0, _ => 0
  | _+1, ω => if bit (ω 0) then ω 0 else pay (fun j => ω j.succ)

private lemma pay_meas (n : ℕ) : Measurable (@pay n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun ω : Fin (n+1) → Pair => if bit (ω 0) then ((ω 0) : ℝ≥0∞) else pay (fun j => ω j.succ))
    apply Measurable.ite
    · exact (bit_meas.comp (measurable_pi_apply 0)) (measurableSet_singleton true)
    · exact measurable_coe_nnreal_ennreal.comp (measurable_pi_apply 0)
    · exact ih.comp (measurable_pi_lambda _ fun j => measurable_pi_apply j.succ)

private lemma hit_iff {n : ℕ} (ω : Fin n → Pair) (i : Fin n) :
    firstTrue (fun j (ω : Fin n → Pair) => bit (ω j)) ω = ↑i ↔
    bit (ω i) = true ∧ ∀ j < i, bit (ω j) = false := by
  unfold firstTrue
  constructor
  · intro h
    refine ⟨(Finset.mem_filter.mp (Finset.mem_of_min h)).2, ?_⟩
    intro j hj
    simpa using Finset.notMem_of_lt_min hj h
  · rintro ⟨hi,hj⟩
    apply le_antisymm
    · exact Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    · apply Finset.le_min
      intro j h'
      apply WithTop.coe_le_coe.mpr
      by_contra! hlt
      have := (Finset.mem_filter.mp h').2
      simp [hj j hlt] at this

private lemma stopped_pay {n : ℕ} (ω : Fin n → Pair) :
    stopped (fun i (ω : Fin n → Pair) => ω i)
      (firstTrue (fun i ω => bit (ω i))) ω = pay ω := by
  unfold stopped
  simp only [hit_iff]
  induction n with
  | zero => simp [pay]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [pay]
    by_cases h : bit (ω 0) = true
    · simp [h, Fin.forall_fin_succ]
    · have hf : bit (ω 0) = false := by simpa using h
      simpa [h, hf, Fin.forall_fin_succ] using ih (fun j => ω j.succ)

private lemma pay_integral {n : ℕ} (μ : Fin n → Measure Pair) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℕ → ℝ≥0∞) (hend : v n = 0)
    (hstep : ∀ i : Fin n, (∫⁻ p, if bit p then (p : ℝ≥0∞) else v (i.val+1) ∂μ i) = v i.val) :
    (∫⁻ ω, pay ω ∂Measure.pi μ) = v 0 := by
  induction n generalizing v with
  | zero => simp [pay, hend]
  | succ n ih =>
    let ν : Fin n → Measure Pair := fun i => μ i.succ
    haveI (i : Fin n) : IsProbabilityMeasure (ν i) := inferInstanceAs (IsProbabilityMeasure (μ i.succ))
    have ht : (∫⁻ ω, pay ω ∂Measure.pi ν) = v 1 := ih ν (fun j => v (j+1)) hend fun i => hstep i.succ
    let f : Pair × (Fin n → Pair) → ℝ≥0∞ := fun p => if bit p.1 then p.1 else pay p.2
    have hm : Measurable f := by
      apply Measurable.ite (bit_meas.comp measurable_fst (measurableSet_singleton true))
      · exact measurable_coe_nnreal_ennreal.comp measurable_fst
      · exact (pay_meas n).comp measurable_snd
    calc
      _ = ∫⁻ p, f p ∂(μ 0).prod (Measure.pi ν) := by
        have he := (measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv f
        simp [f, pay, ν, MeasurableEquiv.piFinSuccAbove, Fin.zero_succAbove] at he ⊢
        convert! he.symm using 1
      _ = _ := by
        rw [lintegral_prod f hm.aemeasurable]
        apply Eq.trans _ (hstep 0)
        apply lintegral_congr
        intro p
        cases h : bit p <;> simp [f,h,ht]
private lemma lo {n : ℕ} (F : Fin n → Measure ℝ≥0) : (∫⁻ ω, pay ω ∂Measure.pi F) ≤ V F := by
  let Z := fun i (ω : Fin n → ℝ≥0) => bit (ω i)
  have hstop : IsStoppingRule (fun i (ω : Fin n → ℝ≥0) => ω i) (firstTrue Z) := by
    intro i
    apply (show obsUpTo Z i ≤ obsUpTo (fun j (ω : Fin n → ℝ≥0) => ω j) i from ?_) _ (firstTrue_isStoppingRule Z i)
    refine iSup_le fun j => iSup_le fun hj => le_iSup_of_le j (le_iSup_of_le hj ?_)
    change MeasurableSpace.comap (bit ∘ (fun ω : Fin n → ℝ≥0 => ω j)) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono bit_meas.comap_le
  refine le_iSup_of_le (firstTrue Z) (le_iSup_of_le hstop ?_)
  exact (lintegral_congr fun ω => (stopped_pay ω).symm).le

private lemma upper {n : ℕ} {F : Fin n → Measure ℝ≥0} (hF : InClass F) : V F ≤ ∑ i, mean (F i) := by
  letI (i : Fin n) : IsProbabilityMeasure (F i) := (hF i).1
  have h : V F ≤ ∑ i, mean (F i) := by
    unfold V
    refine iSup_le fun τ => iSup_le fun _ => ?_
    calc
      _ ≤ ∫⁻ ω : Fin n → ℝ≥0, ∑ i, (ω i : ℝ≥0∞) ∂Measure.pi F := by
        apply lintegral_mono
        intro ω
        unfold stopped
        exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = _ := by
        rw [lintegral_finsetSum (f := fun (i : Fin n) (ω : Fin n → ℝ≥0) => (ω i : ℝ≥0∞)) Finset.univ (fun i _ => measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i))]
        exact Finset.sum_congr rfl fun i _ => (measurePreserving_eval F i).lintegral_comp measurable_coe_nnreal_ennreal
  exact h

private lemma validXq (ε : ℝ) (n : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    InClass (Xq ε n q) := by
  intro i
  unfold Xq
  split
  · exact ⟨inferInstance, by simp⟩
  · constructor
    · constructor
      simp [twoPoint, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
    · simp [twoPoint, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
        ENNReal.mul_ne_top]

private noncomputable def gain (ε q : ℝ) := q + Real.exp (-ε)*(1-q)
private noncomputable def lowerVal (ε q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => gain ε q + (1-q)*lowerVal ε q k

private lemma value_bounds (ε q : ℝ) (hq : q ∈ Set.Ioo 0 1) (k : ℕ) :
    ENNReal.ofReal (lowerVal ε q k) ≤ V (Xq ε (k+1) q) ∧
      V (Xq ε (k+1) q) ≤ ENNReal.ofReal ((k:ℝ)*gain ε q+1) := by
  let n := k+1
  let F := Xq ε n q
  have hf := validXq ε n hq.1.le hq.2.le
  haveI (i : Fin n) : IsProbabilityMeasure (F i) := (hf i).1
  let a := 1 + Real.exp (-ε)*(1-q)/q
  have hq' : 0 ≤ 1-q := sub_nonneg.mpr hq.2.le
  have ha : 0 < a := by dsimp [a]; positivity [hq.1]
  have hag : q*a = gain ε q := by dsimp [a,gain]; field_simp [hq.1.ne']
  have hm : ENNReal.ofReal q * (a.toNNReal : ℝ≥0∞) = ENNReal.ofReal (gain ε q) := by
    rw [← hag, ENNReal.ofReal_mul hq.1.le]; rfl
  have hg : 0 ≤ gain ε q := hag ▸ mul_nonneg hq.1.le ha.le
  have hv (j : ℕ) : 0 ≤ lowerVal ε q j := by
    induction j with
    | zero => simp [lowerVal]
    | succ j ih => exact add_nonneg hg (mul_nonneg hq' ih)
  constructor
  · let v (j : ℕ) := if j < n then ENNReal.ofReal (lowerVal ε q (k-j)) else 0
    apply le_trans _ (lo F)
    have hin := pay_integral F v (by simp [v]) (by
      intro i
      by_cases hi : i.val+1 = n
      · have hik : i.val = k := by dsimp [n] at hi; omega
        simp [v,F,Xq,hi,i.isLt,hik,bit,lowerVal,n]
      · have hil : i.val+1 < n := by omega
        have hsub : k-i.val = (k-(i.val+1))+1 := by dsimp [n] at hil; omega
        have hane : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
        change (∫⁻ p : Pair, if bit p then (p : ℝ≥0∞) else v (i.val+1) ∂F i) = v i.val
        have hFi : F i = twoPoint q a.toNNReal := if_neg hi
        rw [hFi]
        simp [v,i.isLt,hil,hsub,lowerVal,twoPoint,bit,hane,lintegral_add_measure,
          lintegral_smul_measure,smul_eq_mul,hm,ENNReal.ofReal_add hg (mul_nonneg hq' (hv _)),
          ENNReal.ofReal_mul hq'])
    simpa [v,n] using hin.ge
  · apply (upper hf).trans
    rw [Fin.sum_univ_castSucc]
    have hlast : mean (F (Fin.last k)) = 1 := by simp [F,Xq,n,mean]
    have hrest (i : Fin k) : mean (F i.castSucc) = ENNReal.ofReal (gain ε q) := by
      have hne : i.val+1 ≠ n := by dsimp [n]; omega
      have hFi : F i.castSucc = twoPoint q a.toNNReal := if_neg hne
      simp [hFi,mean,twoPoint,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,hm]
    change (∑ i : Fin k, mean (F i.castSucc)) + mean (F (Fin.last k)) ≤ _
    simp [hrest, hlast, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hg) zero_le_one,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), nsmul_eq_mul]

private theorem nonprivate_limit (ε : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun q : ℝ => V (Xq ε n q)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (((n:ℝ)-1)*Real.exp (-ε)+1))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.cast_succ,add_sub_cancel_right]
  have hlow (j : ℕ) : Continuous (fun q => lowerVal ε q j) := by
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      simp only [lowerVal,gain]
      fun_prop
  have hz (j : ℕ) : lowerVal ε 0 j = (j:ℝ)*Real.exp (-ε)+1 := by
    induction j with
    | zero => simp [lowerVal]
    | succ j ih => simp [lowerVal,gain,ih]; ring
  have hs : ∀ᶠ q : ℝ in 𝓝[>] 0, q ∈ Set.Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with q h0 h1
    exact ⟨h0,h1⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (hs.mono fun q h => (value_bounds ε q h k).1)
    (hs.mono fun q h => (value_bounds ε q h k).2)
  · simpa [ContinuousWithinAt, Function.comp_def, hz] using ((ENNReal.continuous_ofReal.comp (hlow k)).continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  · have hc : Continuous (fun q => ENNReal.ofReal ((k:ℝ)*gain ε q+1)) := ENNReal.continuous_ofReal.comp (by unfold gain; fun_prop)
    simpa [ContinuousWithinAt, gain] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)

theorem solution (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun q : ℝ => W ε (Xq ε n q) / V (Xq ε n q)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (Real.exp ε / ((n : ℝ) - 1 + Real.exp ε)))) := by
  have hden := nonprivate_limit ε n hn
  have hnum : Tendsto (fun q : ℝ => W ε (Xq ε n q)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with q h0 h1
    exact (Xq_private_value ε hε n hn q ⟨h0,h1⟩).symm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < ((n:ℝ)-1)*Real.exp (-ε)+1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (Real.exp_pos (-ε)).le]
  have hr : (1:ℝ) / (((n:ℝ)-1)*Real.exp (-ε)+1) = Real.exp ε / ((n:ℝ)-1+Real.exp ε) := by
    rw [Real.exp_neg]
    have h2 : 0 < (n:ℝ)-1+Real.exp ε := by linarith [Real.exp_pos ε]
    field_simp
  rw [← hr, ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
  exact ENNReal.Tendsto.div hnum (by simp) hden (by simp)
