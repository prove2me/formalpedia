-- Prove2me | solution 1 for HighUncertHT.Game.aemeasurable_supNorm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:04:31.491765+00:00
-- url     : https://prove2.me/submissions/762d97e1-dafe-4a91-b0c4-a65f84147874

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Theorems.hex_e4.hex_53.Thm_HighUncertHT_Game_ae_ctrlPath_mem_pathSpace

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace HighUncertHT.Game.AeMeas

variable {L : ℕ}

/-! ### Measurability of the control path -/

lemma measurable_policy {S : Setting L} {n : ℕ} (f : AdversaryControl S n) (i : ℕ) (ℓ : Fin L) :
    Measurable (fun x => f.policy i x ℓ) := by
  have hcoe : Measurable (fun x => ((f.policy i x ℓ : ProbabilityMeasure ℝ) : Measure ℝ)) := by
    have h := (Measure.measurable_map _ (measurable_pi_apply ℓ)).comp (f.kernel i).measurable
    convert h using 1
    funext x
    classical
    simp only [Function.comp_apply, f.kernel_eq, Measure.pi_map_eval]
    simp
  exact hcoe.subtype_mk

lemma measurable_ctrlPath {S : Setting L} {n : ℕ} (f : AdversaryControl S n) :
    Measurable f.ctrlPath := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Measurable.prodMk (measurable_pi_lambda _ fun ℓ => ?_) (measurable_pi_apply (i + 1))
  exact (measurable_policy f i ℓ).comp (Preorder.measurable_frestrictLe i)


/-! ### Reduction of the sup norm to a countable supremum -/

/-- the countable set `{t} ∪ (ℚ ∩ [0, t])` -/
def Dset (t : ℝ) : Set ℝ := insert t ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ t})

lemma Dset_countable (t : ℝ) : (Dset t).Countable :=
  ((Set.to_countable _).image _).insert t

lemma Dset_subset {t : ℝ} (ht : 0 ≤ t) : Dset t ⊆ Set.Icc 0 t := by
  rintro x (rfl | ⟨q, hq, rfl⟩)
  · exact ⟨ht, le_rfl⟩
  · exact hq

lemma supNorm_eq_Dset (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ s ∈ Set.Ico 0 t, ContinuousWithinAt g (Set.Ioi s) s) :
    supNorm g t = ⨆ q ∈ Dset t, ENNReal.ofReal |g q| := by
  unfold supNorm
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · exact le_iSup₂ (f := fun q (_ : q ∈ Dset s) => ENNReal.ofReal |g q|) s (Set.mem_insert _ _)
    have hex : ∀ k : ℕ, ∃ q : ℚ, s < q ∧ (q : ℝ) < min t (s + 1 / ((k : ℝ) + 1)) := fun k =>
      exists_rat_btwn (lt_min hst (lt_add_of_pos_right s (by positivity)))
    choose q hq1 hq2 using hex
    have hqt : Tendsto (fun k => (q k : ℝ)) atTop (𝓝[>] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => hq1 k⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun k => (hq1 k).le) (fun k => ((hq2 k).trans_le (min_le_right _ _)).le)
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add s
      simpa using this
    have hφ : Tendsto (fun k => ENNReal.ofReal |g (q k)|) atTop (𝓝 (ENNReal.ofReal |g s|)) :=
      ((ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp
        ((hg s ⟨hs.1, hst⟩).tendsto.comp hqt))
    refine le_of_tendsto' hφ fun k => ?_
    refine le_iSup₂ (f := fun q (_ : q ∈ Dset t) => ENNReal.ofReal |g q|) (q k : ℝ) ?_
    exact Set.mem_insert_of_mem _ ⟨q k, ⟨hs.1.trans (hq1 k).le,
      ((hq2 k).trans_le (min_le_left _ _)).le⟩, rfl⟩
  · exact iSup₂_le fun q hq => le_iSup₂ (f := fun q (_ : q ∈ Set.Icc 0 t) => ENNReal.ofReal |g q|)
      q (Dset_subset ht hq)


/-! ### Pathwise regularity -/

section path

variable {n : ℕ} {a : ControlPath L} {B : EffortPath L}

lemma B_mono (hB : LipSim B) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (ℓ : Fin L) :
    B s ℓ ≤ B s' ℓ := by
  rcases eq_or_lt_of_le hss with rfl | hlt
  · exact le_rfl
  have h := ((hB.2 s s' hs hlt).1 ℓ).1
  have hd : 0 < s' - s := sub_pos.2 hlt
  have := mul_nonneg h hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith

lemma B_lip (hB : LipSim B) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (ℓ : Fin L) :
    B s' ℓ ≤ B s ℓ + (s' - s) := by
  rcases eq_or_lt_of_le hss with rfl | hlt
  · simp
  have h := ((hB.2 s s' hs hlt).1 ℓ).2
  have hd : 0 < s' - s := sub_pos.2 hlt
  rw [div_le_one hd] at h
  linarith

lemma B_tendsto (hB : LipSim B) {s : ℝ} (hs : 0 ≤ s) (ℓ : Fin L) :
    Tendsto (fun s' => B s' ℓ) (𝓝[>] s) (𝓝 (B s ℓ)) := by
  have hup : Tendsto (fun s' : ℝ => B s ℓ + (s' - s)) (𝓝[>] s) (𝓝 (B s ℓ)) := by
    have : Tendsto (fun s' : ℝ => B s ℓ + (s' - s)) (𝓝 s) (𝓝 (B s ℓ + (s - s))) :=
      (continuous_const.add (continuous_id.sub continuous_const)).tendsto s
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s' hs'
    exact B_mono hB hs (le_of_lt hs') ℓ
  · filter_upwards [self_mem_nhdsWithin] with s' hs'
    exact B_lip hB hs (le_of_lt hs') ℓ

open Classical in
/-- departures with the monotone reading of the departure condition -/
noncomputable def depM (n : ℕ) (a : ControlPath L) (B : EffortPath L) (s : ℝ) (ℓ : Fin L) : ℕ :=
  ((Finset.range (⌊(n : ℝ) * s⌋₊ + 1)).filter
    (fun k : ℕ => arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s ℓ)).sup id

lemma departures_eq (hB : LipSim B) {s : ℝ} (hs : 0 ≤ s) (ℓ : Fin L) :
    departures n a B s ℓ = depM n a B s ℓ := by
  classical
  unfold departures depM
  congr 1
  apply Finset.filter_congr
  intro k _
  constructor
  · rintro ⟨s', hs', h⟩
    exact h.trans (mul_le_mul_of_nonneg_left (B_mono hB hs'.1 hs'.2 ℓ) (Nat.cast_nonneg n))
  · intro h
    exact ⟨s, ⟨hs, le_rfl⟩, h⟩

lemma floor_eventually (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ s' in 𝓝[>] s, ⌊(n : ℝ) * s'⌋₊ = ⌊(n : ℝ) * s⌋₊ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : s < ((⌊(n : ℝ) * s⌋₊ : ℝ) + 1) / n := by
    rw [lt_div_iff₀ hnpos, mul_comm]
    exact Nat.lt_floor_add_one _
  filter_upwards [Ioo_mem_nhdsGT hc] with s' hs'
  rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) (hs.trans hs'.1.le))]
  constructor
  · exact (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hs'.1.le hnpos.le)
  · have := hs'.2
    rw [lt_div_iff₀ hnpos] at this
    linarith

lemma depM_eventually (hn : 1 ≤ n) (hB : LipSim B) {s : ℝ} (hs : 0 ≤ s) (ℓ : Fin L) :
    ∀ᶠ s' in 𝓝[>] s, depM n a B s' ℓ = depM n a B s ℓ := by
  classical
  have hk : ∀ k ∈ Finset.range (⌊(n : ℝ) * s⌋₊ + 1), ∀ᶠ s' in 𝓝[>] s,
      (arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s' ℓ ↔ arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s ℓ) := by
    intro k _
    by_cases h : arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s ℓ
    · filter_upwards [self_mem_nhdsWithin] with s' hs'
      exact ⟨fun _ => h, fun _ => h.trans (mul_le_mul_of_nonneg_left
        (B_mono hB hs (le_of_lt hs') ℓ) (Nat.cast_nonneg n))⟩
    · push Not at h
      filter_upwards [((B_tendsto hB hs ℓ).const_mul (n : ℝ)).eventually (gt_mem_nhds h)]
        with s' hs'
      exact ⟨fun h' => absurd h' (not_le.2 hs'), fun h' => absurd h' (not_le.2 h)⟩
  filter_upwards [floor_eventually hn hs, (eventually_all_finset _).2 hk] with s' h1 h2
  unfold depM
  rw [h1]
  congr 1
  exact Finset.filter_congr fun k hk => h2 k hk

lemma queue_rc (hn : 1 ≤ n) (hB : LipSim B) {s : ℝ} (hs : 0 ≤ s) (ℓ : Fin L) :
    ContinuousWithinAt (fun s' => scaledQueue n a B s' ℓ) (Set.Ioi s) s := by
  unfold ContinuousWithinAt
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [floor_eventually hn hs, depM_eventually (a := a) hn hB hs ℓ, self_mem_nhdsWithin]
    with s' h1 h2 h3
  simp only [scaledQueue, queue, departures_eq hB hs, departures_eq hB (hs.trans (le_of_lt h3)),
    h1, h2]

lemma workload_rc (hn : 1 ≤ n) (hB : LipSim B) {s : ℝ} (hs : 0 ≤ s) (ℓ : Fin L) :
    ContinuousWithinAt (fun s' => scaledWorkload n a B s' ℓ) (Set.Ioi s) s := by
  unfold ContinuousWithinAt
  have h : Tendsto (fun s' => scale n (arrivals n a s ℓ - n * B s' ℓ)) (𝓝[>] s)
      (𝓝 (scaledWorkload n a B s ℓ)) := by
    unfold scale scaledWorkload workload
    exact (tendsto_const_nhds.sub ((B_tendsto hB hs ℓ).const_mul _)).const_mul _
  refine h.congr' ?_
  filter_upwards [floor_eventually hn hs] with s' h1
  simp only [scaledWorkload, workload, arrivals, h1]

end path


/-! ### Measurability at a fixed time -/

open Classical in
lemma measurable_filter_sup {α : Type*} [MeasurableSpace α] (N : ℕ) (P : ℕ → α → Prop)
    (hP : ∀ k, MeasurableSet {x | P k x}) :
    Measurable (fun x => ((Finset.range N).filter (fun k => P k x)).sup id) := by
  let c : α → (Fin N → Bool) := fun x k => if P k x then true else false
  have hc : Measurable c := measurable_pi_lambda _ fun k =>
    Measurable.ite (hP k) measurable_const measurable_const
  have hG : Measurable (fun b : Fin N → Bool =>
      ((Finset.range N).filter (fun k => ∃ h : k < N, b ⟨k, h⟩ = true)).sup id) :=
    measurable_of_countable _
  convert hG.comp hc using 1
  funext x
  simp only [Function.comp_apply]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  simp [c, hk]

lemma measurable_arrivals (n : ℕ) (t : ℝ) (ℓ : Fin L) :
    Measurable (fun a : ControlPath L => arrivals n a t ℓ) := by
  unfold arrivals
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply ℓ).comp (measurable_snd.comp (measurable_pi_apply i))

section meas

variable (n : ℕ) (β : ControlPath L → EffortPath L) (cq cw : Fin L → ℝ) {a : ControlPath L}

lemma measurable_eval (hβ : Measurable β) (s : ℝ) (ℓ : Fin L) :
    Measurable (fun a => β a s ℓ) :=
  (measurable_pi_apply ℓ).comp ((measurable_pi_apply s).comp hβ)

lemma measurable_depM (hβ : Measurable β) (s : ℝ) (ℓ : Fin L) :
    Measurable (fun a => depM n a (β a) s ℓ) := by
  unfold depM
  exact measurable_filter_sup _ _ fun k =>
    measurableSet_le (measurable_arrivals n _ ℓ) ((measurable_eval β hβ s ℓ).const_mul _)

/-- the combination `Σ_ℓ (c_q^ℓ Q̂^ℓ + c_w^ℓ Ŵ^ℓ)` along the path `a` -/
noncomputable def gfun (a : ControlPath L) (s : ℝ) : ℝ :=
  ∑ ℓ, (cq ℓ * scaledQueue n a (β a) s ℓ + cw ℓ * scaledWorkload n a (β a) s ℓ)

/-- its measurable version -/
noncomputable def gM (a : ControlPath L) (s : ℝ) : ℝ :=
  ∑ ℓ, (cq ℓ * scale n ((⌊(n : ℝ) * s⌋₊ - depM n a (β a) s ℓ : ℕ) : ℝ) +
    cw ℓ * scaledWorkload n a (β a) s ℓ)

lemma measurable_gM (hβ : Measurable β) (s : ℝ) : Measurable (fun a => gM n β cq cw a s) := by
  unfold gM scaledWorkload workload scale
  refine Finset.measurable_sum _ fun ℓ _ => ?_
  refine Measurable.add (Measurable.const_mul ?_ _) (Measurable.const_mul (Measurable.const_mul
    ((measurable_arrivals n s ℓ).sub ((measurable_eval β hβ s ℓ).const_mul _)) _) _)
  refine Measurable.const_mul ?_ _
  exact (measurable_from_nat (f := fun m : ℕ => ((⌊(n : ℝ) * s⌋₊ - m : ℕ) : ℝ))).comp
    (measurable_depM n β hβ s ℓ)

lemma gfun_eq (hB : LipSim (β a)) {s : ℝ} (hs : 0 ≤ s) : gfun n β cq cw a s = gM n β cq cw a s := by
  unfold gfun gM scaledQueue queue
  simp only [departures_eq hB hs]

lemma gfun_rc (hn : 1 ≤ n) (hB : LipSim (β a)) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousWithinAt (gfun n β cq cw a) (Set.Ioi s) s := by
  unfold gfun
  have : ∀ ℓ ∈ (Finset.univ : Finset (Fin L)), ContinuousWithinAt (fun s' =>
      cq ℓ * scaledQueue n a (β a) s' ℓ + cw ℓ * scaledWorkload n a (β a) s' ℓ) (Set.Ioi s) s :=
    fun ℓ _ => ((queue_rc hn hB hs ℓ).const_smul (cq ℓ)).add
      ((workload_rc hn hB hs ℓ).const_smul (cw ℓ))
  exact tendsto_finsetSum _ this

end meas

end HighUncertHT.Game.AeMeas

open HighUncertHT.Game HighUncertHT.Game.AeMeas in
theorem solution {L : ℕ} (S : Setting L) (n : ℕ) (hn : 1 ≤ n)
    (f : AdversaryControl S n) (β : ControlPath L → EffortPath L)
    (hβ : β ∈ admissibleStrategies S n) (cq cw : Fin L → ℝ) (t : ℝ) :
    AEMeasurable (fun ω => supNorm (fun s => ∑ ℓ,
      (cq ℓ * scaledQueue n (f.ctrlPath ω) (β (f.ctrlPath ω)) s ℓ +
        cw ℓ * scaledWorkload n (f.ctrlPath ω) (β (f.ctrlPath ω)) s ℓ)) t) f.law := by
  by_cases ht : t < 0
  · have h0 : (fun ω => supNorm (fun s => ∑ ℓ,
        (cq ℓ * scaledQueue n (f.ctrlPath ω) (β (f.ctrlPath ω)) s ℓ +
          cw ℓ * scaledWorkload n (f.ctrlPath ω) (β (f.ctrlPath ω)) s ℓ)) t) = fun _ => 0 := by
      funext ω
      simp [supNorm, Set.Icc_eq_empty (not_le.2 ht)]
    rw [h0]
    exact aemeasurable_const
  push Not at ht
  have hΦ : Measurable (fun a => ⨆ q ∈ Dset t, ENNReal.ofReal |gM n β cq cw a q|) :=
    Measurable.biSup _ (Dset_countable t) fun q _ =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (measurable_gM n β cq cw hβ.1 q))
  refine (hΦ.comp (measurable_ctrlPath f)).aemeasurable.congr ?_
  filter_upwards [ae_ctrlPath_mem_pathSpace S n f] with ω hω
  have hB := hβ.2.1 _ hω
  change (⨆ q ∈ Dset t, ENNReal.ofReal |gM n β cq cw (f.ctrlPath ω) q|) =
    supNorm (gfun n β cq cw (f.ctrlPath ω)) t
  rw [supNorm_eq_Dset _ ht (fun s hs => gfun_rc n β cq cw hn hB hs.1)]
  refine iSup_congr fun q => iSup_congr fun hq => ?_
  rw [gfun_eq n β cq cw hB (Dset_subset ht hq).1]
