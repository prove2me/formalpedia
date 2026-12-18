-- Prove2me | solution 1 for OLOBidRobust.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:25.034498+00:00
-- url     : https://prove2.me/submissions/144b54b8-6cb6-4400-aebc-4fe2ed0ce52d

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_b9.hex_bd.Def_OLOBidRobust_Known
import Definitions.hex_3c.hex_77.Def_OLOBidRobust_Unknown
import Theorems.hex_e5.hex_aa.Thm_OfflineCensoredPricing_Identifiability_lemma_A_2

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

lemma genInv_mem (F : ℝ → ℝ) (y : ℝ) : genInv F y ∈ Icc (0 : ℝ) 1 := by
  unfold genInv
  by_cases h : {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ y ≤ F v}.Nonempty
  · obtain ⟨w, hw⟩ := h
    constructor
    · exact le_csInf ⟨w, hw⟩ (fun v hv => hv.1.1)
    · exact (csInf_le ⟨0, fun v hv => hv.1.1⟩ hw).trans hw.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
    exact ⟨le_rfl, zero_le_one⟩

lemma myer_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    BddAbove ((fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have h1 := cdf_nonneg μ r
  have h2 := cdf_le_one μ r
  nlinarith [hr.1, hr.2]

lemma myer_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] : 0 ≤ Myer (cdf μ) := by
  unfold Myer
  have : (0 : ℝ) * (1 - cdf μ 0) ∈ (fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have := le_csSup (myer_bdd μ) this
  simpa using this

/-- `y · F⁻(1 − y) ≤ Myer(F)` for `y ∈ [0, 1]`. -/
lemma mul_genInv_le_myer (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ)
    (hy0 : 0 ≤ y) :
    y * genInv (cdf μ) (1 - y) ≤ Myer (cdf μ) := by
  set r := genInv (cdf μ) (1 - y) with hr
  have hrmem := genInv_mem (cdf μ) (1 - y)
  rcases eq_or_lt_of_le hy0 with hy | hy
  · rw [← hy, zero_mul]; exact myer_nonneg μ
  rcases eq_or_lt_of_le hrmem.1 with hr0 | hr0
  · have : r = 0 := hr0.symm
    rw [this, mul_zero]; exact myer_nonneg μ
  refine le_of_forall_lt_imp_le_of_dense (fun c hc => ?_)
  -- pick r' = max (c / y) 0 < r
  set r' := max (c / y) 0 with hr'
  have hcy : c / y < r := by rw [div_lt_iff₀ hy]; linarith
  have hr'r : r' < r := max_lt hcy hr0
  have hr'0 : 0 ≤ r' := le_max_right _ _
  have hr'1 : r' ≤ 1 := hr'r.le.trans hrmem.2
  -- F r' < 1 - y
  have hF : cdf μ r' < 1 - y := by
    by_contra hcon
    push Not at hcon
    have : r ≤ r' := csInf_le ⟨0, fun v hv => hv.1.1⟩ ⟨⟨hr'0, hr'1⟩, hcon⟩
    linarith
  have hmem : r' * (1 - cdf μ r') ∈ (fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1 :=
    ⟨r', ⟨hr'0, hr'1⟩, rfl⟩
  have h1 := le_csSup (myer_bdd μ) hmem
  have h2 : c ≤ r' * y := by
    have : c / y ≤ r' := le_max_left _ _
    rwa [div_le_iff₀ hy] at this
  have h3 : r' * y ≤ r' * (1 - cdf μ r') := mul_le_mul_of_nonneg_left (by linarith) hr'0
  unfold Myer
  linarith

lemma bid_le_iff {ε : ℝ} (hε : 0 < ε) {K : ℕ} (i j : Fin (K + 1)) :
    bid ε i ≤ bid ε j ↔ i ≤ j := by
  unfold bid
  rw [mul_le_mul_iff_left₀ hε, Nat.cast_le]
  exact Iff.rfl

/-- The pointwise Abel identity `1(i ≤ n) b_n = b_i 1(i ≤ n) + ε ∑_{k ≥ i} 1(k + 1 ≤ n)`. -/
lemma rev_pointwise {ε : ℝ} (hε : 0 < ε) {K : ℕ} (i n : Fin (K + 1)) :
    (if bid ε i ≤ bid ε n then bid ε n else 0) =
      bid ε i * (if i ≤ n then 1 else 0) +
        ε * ∑ k : Fin K, (if i.val ≤ k.val then (if k.val + 1 ≤ n.val then (1 : ℝ) else 0) else 0) := by
  simp only [bid_le_iff hε]
  have hcount : ∑ k : Fin K, (if i.val ≤ k.val then (if k.val + 1 ≤ n.val then (1 : ℝ) else 0) else 0)
      = ((Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h1 : i.val ≤ k.val <;> by_cases h2 : k.val + 1 ≤ n.val <;> simp [h1, h2]
  rw [hcount]
  have hcard : (Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).card =
      n.val - i.val := by
    have : (Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).map
        Fin.valEmbedding = Finset.Ico i.val n.val := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
      · intro h; exact ⟨⟨m, by omega⟩, ⟨h.1, by simp; omega⟩, rfl⟩
    rw [← Finset.card_map, this, Nat.card_Ico]
  rw [hcard]
  unfold bid
  by_cases h : i ≤ n
  · have h' : i.val ≤ n.val := h
    rw [if_pos h, if_pos h, Nat.cast_sub h']
    ring
  · have h' : n.val < i.val := by
      rw [Fin.le_iff_val_le_val] at h; omega
    rw [if_neg h, if_neg h, Nat.sub_eq_zero_of_le h'.le]
    simp

lemma ite_one_eq_indicator (P : ℝ → Prop) [DecidablePred P] :
    (fun v => if P v then (1 : ℝ) else 0) = {v | P v}.indicator 1 := by
  ext v; simp [Set.indicator]

lemma integral_ite_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {v | P v}) :
    ∫ v, (if P v then (1 : ℝ) else 0) ∂μ = (μ {v | P v}).toReal := by
  rw [ite_one_eq_indicator, integral_indicator_one hP, measureReal_def]

lemma integrable_ite_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {v | P v}) :
    Integrable (fun v => if P v then (1 : ℝ) else 0) μ := by
  rw [ite_one_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator hP

/-- Revenue of a measurable strategy against `h = b_i`, in quantile form. -/
lemma revSb_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i = bid ε i * (μ {v | i ≤ s v}).toReal +
      ε * ∑ k : Fin K, (if i.val ≤ k.val then pS μ s k else 0) := by
  unfold RevSb
  simp_rw [rev_pointwise hε i]
  have hmS : ∀ (P : Fin (K + 1) → Prop), MeasurableSet {v | P (s v)} := fun P =>
    hs (MeasurableSet.of_discrete (s := {n | P n}))
  have hint1 : Integrable (fun v => bid ε i * (if i ≤ s v then (1 : ℝ) else 0)) μ :=
    (integrable_ite_one μ (fun v => i ≤ s v) (hmS (fun n => i ≤ n))).const_mul _
  have hintk : ∀ k : Fin K, Integrable (fun v =>
      (if i.val ≤ k.val then (if k.val + 1 ≤ (s v).val then (1 : ℝ) else 0) else 0)) μ := by
    intro k
    by_cases h1 : i.val ≤ k.val
    · simp only [h1, if_true]
      exact integrable_ite_one μ (fun v => k.val + 1 ≤ (s v).val) (hmS (fun n => k.val + 1 ≤ n.val))
    · simp only [h1, if_false]; exact integrable_const _
  rw [integral_add hint1 ((integrable_finset_sum _ (fun k _ => hintk k)).const_mul ε),
    integral_const_mul, integral_const_mul, integral_finset_sum _ (fun k _ => hintk k)]
  congr 1
  · congr 1
    exact integral_ite_one μ (fun v => i ≤ s v) (hmS (fun n => i ≤ n))
  · congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h1 : i.val ≤ k.val
    · simp only [if_pos h1]
      exact integral_ite_one μ (fun v => k.val + 1 ≤ (s v).val) (hmS (fun n => k.val + 1 ≤ n.val))
    · simp [h1]

lemma pS_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K) (k : Fin K) :
    pS μ s k ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    unfold pS
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩

/-- One round of Theorem 2: `Rev(s, b_i) ≤ Myer(F) + ⟨∇u(p | F, b_i), 0 − p⟩`. -/
lemma round_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i ≤ Myer (cdf μ) +
      ∑ k, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) := by
  rw [revSb_eq μ hε s hs i]
  by_cases hi : i.val = 0
  · have hb : bid ε i = 0 := by simp [bid, hi]
    rw [hb, zero_mul, zero_add]
    have hg : ∀ k : Fin K, gradP (cdf μ) ε (pS μ s) i k = -ε := by
      intro k; unfold gradP; rw [if_neg (by omega), if_neg (by omega)]
    simp_rw [hg, hi, zero_le, if_true]
    have := myer_nonneg μ
    rw [Finset.mul_sum]
    have : ∑ k : Fin K, -ε * (0 - pS μ s k) = ∑ k : Fin K, ε * pS μ s k :=
      Finset.sum_congr rfl (fun k _ => by ring)
    linarith
  · set i' : Fin K := ⟨i.val - 1, by omega⟩ with hi'
    have hpi : pExt (pS μ s) i.val = pS μ s i' := by
      unfold pExt; rw [dif_neg hi, dif_pos (by omega)]
    have hmeas : (μ {v | i ≤ s v}).toReal = pS μ s i' := by
      unfold pS
      congr 2
      ext v
      simp only [Set.mem_setOf_eq, Fin.le_iff_val_le_val, hi']
      omega
    rw [hmeas]
    have hsplit : ∑ k, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) =
        -(genInv (cdf μ) (1 - pS μ s i') - bid ε i) * pS μ s i' +
          ε * ∑ k : Fin K, (if i.val ≤ k.val then pS μ s k else 0) := by
      have hterm : ∀ k : Fin K, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) =
          (if k = i' then -(genInv (cdf μ) (1 - pS μ s i') - bid ε i) * pS μ s i' else 0) +
            ε * (if i.val ≤ k.val then pS μ s k else 0) := by
        intro k
        unfold gradP
        rw [hpi]
        by_cases h1 : k.val + 1 < i.val
        · have : k ≠ i' := by intro h; rw [h] at h1; simp [hi'] at h1; omega
          rw [if_pos h1, if_neg this, if_neg (by omega)]; ring
        · by_cases h2 : k.val + 1 = i.val
          · have : k = i' := by ext; simp [hi']; omega
            rw [if_neg h1, if_pos h2, if_pos this, if_neg (by omega), this]; ring
          · have : k ≠ i' := by intro h; rw [h] at h2; simp [hi'] at h2; omega
            rw [if_neg h1, if_neg h2, if_neg this, if_pos (by omega)]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i', if_pos (Finset.mem_univ _),
        Finset.mul_sum]
    rw [hsplit]
    have hy := (pS_mem μ s i').1
    have := mul_genInv_le_myer μ (pS μ s i') hy
    nlinarith

lemma gradP_abs_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hεK : ε ≤ 1 / K) (F : ℝ → ℝ) (p : Fin K → ℝ)
    (i : Fin (K + 1)) (k : Fin K) : |gradP F ε p i k| ≤ 1 := by
  have hK : (K : ℝ) * ε ≤ 1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h]
    · have : (0 : ℝ) < K := by exact_mod_cast h
      rw [le_div_iff₀ this] at hεK; linarith
  have hb0 : 0 ≤ bid ε i := by unfold bid; positivity
  have hb1 : bid ε i ≤ 1 := by
    unfold bid
    have : ((i : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt)
    nlinarith
  have hε1 : ε ≤ 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by
      intro h; subst h; exact Fin.elim0 k))
    nlinarith
  have hg := genInv_mem F (1 - pExt p i.val)
  unfold gradP
  split_ifs
  · simp
  · rw [abs_le]; constructor <;> linarith [hg.1, hg.2]
  · rw [abs_le]; constructor <;> linarith

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

/-- A CDF-like function on `[0, 1]`: monotone, right-continuous on `[0, 1)`, `F 0 ≥ 0`, `F 1 = 1`. -/
structure GoodCDF (F : ℝ → ℝ) : Prop where
  mono : MonotoneOn F (Icc 0 1)
  rc : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt F (Ici x) x
  zero_le : 0 ≤ F 0
  one : F 1 = 1

lemma genInv_set_bdd (F : ℝ → ℝ) (u : ℝ) :
    BddBelow {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v} := ⟨0, fun _ hv => hv.1.1⟩

lemma genInv_le_of {F : ℝ → ℝ} {u x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : u ≤ F x) :
    genInv F u ≤ x := csInf_le (genInv_set_bdd F u) ⟨hx, h⟩

lemma le_F_genInv {F : ℝ → ℝ} (hF : GoodCDF F) {u : ℝ} (hu : u ≤ 1) :
    u ≤ F (genInv F u) := by
  set S := {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v}
  have hne : S.Nonempty := ⟨1, ⟨le_rfl.trans' zero_le_one, le_rfl⟩, by rw [hF.one]; exact hu⟩
  have ha : sInf S ∈ Icc (0 : ℝ) 1 := genInv_mem F u
  change u ≤ F (sInf S)
  set a := sInf S
  rcases eq_or_lt_of_le ha.2 with h1 | h1
  · rw [h1, hF.one]; exact hu
  -- F ≥ u on (a, 1]
  have hev : ∀ v ∈ Ioc a 1, u ≤ F v := by
    intro v hv
    obtain ⟨w, hwS, hwv⟩ := exists_lt_of_csInf_lt hne hv.1
    exact hwS.2.trans (hF.mono hwS.1 ⟨by linarith [ha.1, hwS.1.1], hv.2⟩ hwv.le)
  have hc : ContinuousWithinAt F (Ioi a) a := (hF.rc a ⟨ha.1, h1⟩).mono Ioi_subset_Ici_self
  refine ge_of_tendsto hc ?_
  have : Ioc a 1 ∈ nhdsWithin a (Ioi a) := Ioc_mem_nhdsGT h1
  filter_upwards [this] with v hv using hev v hv

lemma genInv_le_iff {F : ℝ → ℝ} (hF : GoodCDF F) {u x : ℝ} (hu : u ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : genInv F u ≤ x ↔ u ≤ F x := by
  constructor
  · intro h
    exact (le_F_genInv hF hu).trans (hF.mono (genInv_mem F u) hx h)
  · exact genInv_le_of hx

lemma lt_genInv_iff {F : ℝ → ℝ} (hF : GoodCDF F) {u x : ℝ} (hu : u ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : x < genInv F u ↔ F x < u := by
  rw [← not_le, genInv_le_iff hF hu hx, not_le]

lemma genInv_mono {F : ℝ → ℝ} (hF : GoodCDF F) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    genInv F a ≤ genInv F b :=
  genInv_le_of (genInv_mem F b) (hab.trans (le_F_genInv hF hb))

lemma genInv_monotoneOn {F : ℝ → ℝ} (hF : GoodCDF F) : MonotoneOn (genInv F) (Iic 1) :=
  fun _ _ _ hb hab => genInv_mono hF hab hb

lemma genInv_zero {F : ℝ → ℝ} (hF : GoodCDF F) : genInv F 0 = 0 :=
  le_antisymm (genInv_le_of ⟨le_rfl, zero_le_one⟩ hF.zero_le) (genInv_mem F 0).1

lemma goodCDF_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    GoodCDF (cdf μ) where
  mono := (monotone_cdf μ).monotoneOn _
  rc := fun x _ => (cdf μ).right_continuous x
  zero_le := cdf_nonneg μ 0
  one := by
    have h1 : μ (Iic 1) = 1 := le_antisymm prob_le_one (hμ ▸ measure_mono Icc_subset_Iic_self)
    have := ofReal_cdf μ 1
    rw [h1] at this
    have h2 := cdf_nonneg μ 1
    rw [← ENNReal.ofReal_one] at this
    exact (ENNReal.ofReal_eq_ofReal_iff h2 zero_le_one).mp this

lemma measure_compl_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [prob_compl_eq_one_sub measurableSet_Icc, hμ, tsub_self]

lemma ae_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1 :=
  measure_eq_zero_iff_ae_notMem.mp (measure_compl_Icc μ hμ) |>.mono (fun v hv => by simpa using hv)

/-- The Lebesgue measure on `(0, 1)`. -/
noncomputable abbrev leb01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure leb01 := ⟨by simp [leb01]⟩

lemma aemeasurable_genInv (F : ℝ → ℝ) (hF : GoodCDF F) : AEMeasurable (genInv F) leb01 :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    ((genInv_monotoneOn hF).mono (fun u hu => hu.2.le))

/-- Quantile transform: `F⁻` pushes the Lebesgue measure on `(0, 1)` forward to `μ`. -/
lemma map_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    leb01.map (genInv (cdf μ)) = μ := by
  have hF := goodCDF_cdf μ hμ
  refine (Measure.ext_of_Iic _ _ (fun x => ?_))
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_genInv _ hF) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  rcases lt_or_ge x 0 with hx | hx
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      intro h; linarith [(genInv_mem (cdf μ) u).1, h.1]
    have h2 : μ (Iic x) = 0 := measure_mono_null (fun v hv => by
      intro hv'; simp only [mem_Iic] at hv; linarith [hv'.1]) (measure_compl_Icc μ hμ)
    rw [h1, h2, measure_empty]
  rcases lt_or_ge x 1 with hx1 | hx1
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = Ioc 0 (cdf μ x) ∩ Ioo 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨⟨hu.1, (genInv_le_iff hF hu.2.le ⟨hx, hx1.le⟩).mp h⟩, hu⟩
      · rintro ⟨h, hu⟩
        exact ⟨(genInv_le_iff hF hu.2.le ⟨hx, hx1.le⟩).mpr h.2, hu⟩
    rw [h1, ← ofReal_cdf μ x]
    have hc1 := cdf_le_one μ x
    have hc0 := cdf_nonneg μ x
    rcases eq_or_lt_of_le hc1 with he | hlt
    · rw [he]
      have : Ioc (0 : ℝ) 1 ∩ Ioo 0 1 = Ioo 0 1 := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
        · exact fun h => h.2
        · exact fun h => ⟨⟨h.1, h.2.le⟩, h⟩
      rw [this, Real.volume_Ioo]; simp
    · have : Ioc (0 : ℝ) (cdf μ x) ∩ Ioo 0 1 = Ioc 0 (cdf μ x) := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, h.1, lt_of_le_of_lt h.2 hlt⟩
      rw [this, Real.volume_Ioc, sub_zero]
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, and_iff_right_iff_imp]
      intro _; exact (genInv_mem _ u).2.trans hx1
    have h2 : μ (Iic x) = 1 :=
      le_antisymm prob_le_one (hμ ▸ measure_mono (fun v hv => by
        simp only [mem_Iic]; exact hv.2.trans hx1))
    rw [h1, h2, Real.volume_Ioo]; simp

lemma integral_eq_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ) :
    ∫ v, g v ∂μ = ∫ u in Ioo (0 : ℝ) 1, g (genInv (cdf μ) u) := by
  have hmap := map_genInv μ hμ
  conv_lhs => rw [← hmap]
  rw [integral_map (aemeasurable_genInv _ (goodCDF_cdf μ hμ)) (by rw [hmap]; exact hg)]

lemma measure_eq_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    μ A = volume (genInv (cdf μ) ⁻¹' A ∩ Ioo 0 1) := by
  conv_lhs => rw [← map_genInv μ hμ]
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_genInv _ (goodCDF_cdf μ hμ)) hA,
    Measure.restrict_apply' measurableSet_Ioo]

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical
namespace OLOBidRobust

/-! ### Measurable strategies -/

lemma measurableSet_strat {K : ℕ} (s : Strategy K) (hs : Measurable s) (P : Fin (K + 1) → Prop) :
    MeasurableSet {v | P (s v)} :=
  hs (MeasurableSet.of_discrete (s := {n | P n}))

lemma integral_comp_strat (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) (φ : Fin (K + 1) → ℝ) :
    ∫ v, φ (s v) ∂μ = ∑ j, φ j * qS μ s j := by
  have hpt : (fun v => φ (s v)) = fun v => ∑ j, φ j * (if s v = j then (1 : ℝ) else 0) := by
    ext v
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (s v) φ, if_pos (Finset.mem_univ _)]
  rw [hpt, integral_finsetSum _ (fun j _ => (integrable_ite_one μ (fun v => s v = j)
    (measurableSet_strat s hs (fun n => n = j))).const_mul _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul, integral_ite_one μ (fun v => s v = j)
    (measurableSet_strat s hs (fun n => n = j))]
  rfl

lemma qS_nonneg (μ : Measure ℝ) {K : ℕ} (s : Strategy K) (j : Fin (K + 1)) : 0 ≤ qS μ s j :=
  ENNReal.toReal_nonneg

lemma sum_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) : ∑ j, qS μ s j = 1 := by
  have := integral_comp_strat μ s hs (fun _ => 1)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
  exact this.symm

lemma qS_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) : qS μ s ∈ QSet K :=
  ⟨qS_nonneg μ s, sum_qS μ s hs⟩

/-! ### Partial sums -/

lemma psum_nonneg {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : 0 ≤ psum q n :=
  Finset.sum_nonneg (fun m _ => hq.1 m)

lemma psum_le_one {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : psum q n ≤ 1 :=
  calc psum q n ≤ ∑ m, q m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun m _ _ => hq.1 m)
    _ = 1 := hq.2

lemma psum_mem {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : psum q n ∈ Icc (0 : ℝ) 1 :=
  ⟨psum_nonneg hq n, psum_le_one hq n⟩

lemma psum_mono {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) {a b : ℕ} (hab : a ≤ b) :
    psum q a ≤ psum q b :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; omega) (fun m _ _ => hq.1 m)

lemma psum_zero {K : ℕ} (q : Fin (K + 1) → ℝ) : psum q 0 = 0 := by
  unfold psum; simp

lemma psum_top {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) : psum q (K + 1) = 1 := by
  unfold psum
  rw [Finset.filter_true_of_mem (fun m _ => m.isLt)]
  exact hq.2

lemma psum_succ {K : ℕ} (q : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    psum q (j.val + 1) = psum q j.val + q j := by
  unfold psum
  have : Finset.univ.filter (fun m : Fin (K + 1) => m.val < j.val + 1) =
      insert j (Finset.univ.filter (fun m : Fin (K + 1) => m.val < j.val)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (h | h)
      · rw [h]; omega
      · omega
  rw [this, Finset.sum_insert (by simp), add_comm]

/-- `∑_{j ≥ i} q_j = 1 − ∑_{j < i} q_j`. -/
lemma sum_ge_eq {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), q j = 1 - psum q i.val := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (K + 1) => i ≤ j) q
  rw [hq.2] at h
  unfold psum
  have : Finset.univ.filter (fun j : Fin (K + 1) => ¬ i ≤ j) =
      Finset.univ.filter (fun m : Fin (K + 1) => m.val < i.val) :=
    Finset.filter_congr (fun m _ => by rw [Fin.le_iff_val_le_val]; omega)
  rw [this] at h; linarith

lemma one_sub_psum_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) (i : Fin (K + 1)) :
    1 - psum (qS μ s) i.val = (μ {v | i ≤ s v}).toReal := by
  rw [← sum_ge_eq (qS_mem μ s hs) i, ← integral_ite_one μ (fun v => i ≤ s v)
    (measurableSet_strat s hs (fun n => i ≤ n))]
  have := integral_comp_strat μ s hs (fun j => if i ≤ j then 1 else 0)
  rw [this, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-! ### The utility of a measurable strategy -/

lemma integrable_indicator_id (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    Integrable (fun v => A.indicator id v) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (measurable_id.indicator hA).aestronglyMeasurable
  · filter_upwards [ae_mem_Icc μ hμ] with v hv
    by_cases h : v ∈ A
    · simp [Set.indicator_of_mem h, abs_of_nonneg hv.1, hv.2]
    · simp [Set.indicator_of_notMem h]

lemma uSb_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    uSb μ ε s i = ∫ v, {v | i ≤ s v}.indicator id v ∂μ -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * qS μ s j := by
  unfold uSb
  simp only [bid_le_iff hε]
  set φ : Fin (K + 1) → ℝ := fun j => if i ≤ j then bid ε j else 0 with hφ
  have hpt : (fun v => if i ≤ s v then v - bid ε (s v) else 0) =
      fun v => {v | i ≤ s v}.indicator id v - φ (s v) := by
    ext v
    by_cases h : i ≤ s v
    · simp [Set.indicator_of_mem (show v ∈ {v | i ≤ s v} from h), hφ, h]
    · simp [Set.indicator_of_notMem (show v ∉ {v | i ≤ s v} from h), hφ, h]
  have h1 := integrable_indicator_id μ hμ _ (measurableSet_strat s hs (fun n => i ≤ n))
  have h2 : Integrable (fun v => φ (s v)) μ := by
    refine (integrable_const (∑ j : Fin (K + 1), |φ j|)).mono' ?_ ?_
    · exact ((measurable_of_countable φ).comp hs).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun v => ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j => |φ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ (s v))
  rw [hpt, integral_sub h1 h2, integral_comp_strat μ s hs φ, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by simp only [hφ]; split_ifs <;> simp)

lemma revSb_eq_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i = RevQb ε (qS μ s) i := by
  unfold RevSb RevQb
  simp only [bid_le_iff hε]
  rw [integral_comp_strat μ s hs (fun j => if i ≤ j then bid ε j else 0), Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-! ### Top-quantile bound (rearrangement) -/

lemma genInv_eq_zero_of_one_lt {F : ℝ → ℝ} (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1) {u : ℝ}
    (hu : 1 < u) : genInv F u = 0 := by
  unfold genInv
  have : {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v} = ∅ := by
    ext v; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hv; linarith [hle v hv]
  rw [this, Real.sInf_empty]

lemma measurable_genInv {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1) :
    Measurable (genInv F) := by
  have hmono : Monotone (fun u => genInv F (min u 1)) := fun a b hab =>
    genInv_mono hF (min_le_min_right 1 hab) (min_le_right _ _)
  have : genInv F = fun u => if u ≤ 1 then genInv F (min u 1) else 0 := by
    ext u
    by_cases hu : u ≤ 1
    · rw [if_pos hu, min_eq_left hu]
    · rw [if_neg hu]
      exact genInv_eq_zero_of_one_lt hle (not_le.mp hu)
  rw [this]
  exact Measurable.ite (p := fun u : ℝ => u ≤ 1) measurableSet_Iic hmono.measurable measurable_const

lemma integrableOn_genInv {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1)
    (S : Set ℝ) (hS : S ⊆ Ioo 0 1) : IntegrableOn (genInv F) S volume := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hS).trans_lt measure_Ioo_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono' (measurable_genInv hF hle).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have := genInv_mem F u
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

/-- Among sets of Lebesgue measure `m` in `(0, 1)`, the integral of the non-decreasing `F⁻` is
largest on the top interval `(1 − m, 1)`. -/
lemma setIntegral_genInv_le {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1)
    (B : Set ℝ) (hB : MeasurableSet B) (hB01 : B ⊆ Ioo 0 1) :
    ∫ u in B, genInv F u ≤ ∫ u in Ioo (1 - volume.real B) 1, genInv F u := by
  set f := genInv F
  set m := volume.real B
  set c := 1 - m
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hm1 : m ≤ 1 := by
    have := measureReal_mono (μ := volume) hB01 (measure_Ioo_lt_top.ne)
    rw [Real.volume_real_Ioo] at this; simpa using this
  have hc0 : 0 ≤ c := by simp only [c]; linarith
  have hc1 : c ≤ 1 := by simp only [c]; linarith
  set C := Ioo c 1
  have hC01 : C ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_le_of_lt hc0 hu.1, hu.2⟩
  have hvC : volume.real C = m := by
    simp only [C, Real.volume_real_Ioo]; rw [max_eq_left (by simp only [c]; linarith)]; ring
  have hiB := integrableOn_genInv hF hle B hB01
  have hiC := integrableOn_genInv hF hle C hC01
  have h1 := integral_inter_add_sdiff (μ := volume) (f := f) (s := B) (t := C) measurableSet_Ioo hiB
  have h2 := integral_inter_add_sdiff (μ := volume) (f := f) (s := C) (t := B) hB hiC
  have hd1 := measureReal_inter_add_sdiff (μ := volume) (s := B) (t := C) measurableSet_Ioo
    ((measure_mono hB01).trans_lt measure_Ioo_lt_top).ne
  have hd2 := measureReal_inter_add_sdiff (μ := volume) (s := C) (t := B) hB
    (measure_Ioo_lt_top).ne
  have hdeq : volume.real (B \ C) = volume.real (C \ B) := by
    rw [inter_comm] at hd2; linarith
  have hfc := genInv_mem F c
  have hle1 : ∫ u in B \ C, f u ≤ ∫ u in B \ C, f c := by
    refine setIntegral_mono_on (hiB.mono_set diff_subset) (integrableOn_const ?_) (hB.diff measurableSet_Ioo) ?_
    · exact ((measure_mono (diff_subset.trans hB01)).trans_lt measure_Ioo_lt_top).ne
    · intro u hu
      have hu01 := hB01 hu.1
      have : u ≤ c := by
        by_contra h; exact hu.2 ⟨not_le.mp h, hu01.2⟩
      exact genInv_mono hF this hc1
  have hle2 : ∫ u in C \ B, f c ≤ ∫ u in C \ B, f u := by
    refine setIntegral_mono_on (integrableOn_const ?_) (hiC.mono_set diff_subset)
      (measurableSet_Ioo.diff hB) ?_
    · exact ((measure_mono (diff_subset.trans hC01)).trans_lt measure_Ioo_lt_top).ne
    · intro u hu
      exact genInv_mono hF hu.1.1.le hu.1.2.le
  rw [setIntegral_const, smul_eq_mul] at hle1 hle2
  rw [hdeq] at hle1
  rw [inter_comm] at h2
  nlinarith

/-- The top-quantile bound: `∫_A v dμ ≤ ∫_{1 − μ(A)}^1 F⁻`. -/
lemma integral_top_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    ∫ v, A.indicator id v ∂μ ≤
      ∫ u in (1 - (μ A).toReal)..1, genInv (cdf μ) u := by
  have hF := goodCDF_cdf μ hμ
  have hle : ∀ v ∈ Icc (0 : ℝ) 1, cdf μ v ≤ 1 := fun v _ => cdf_le_one μ v
  have hmeas := measurable_genInv hF hle
  rw [integral_eq_genInv μ hμ _ (measurable_id.indicator hA).aestronglyMeasurable]
  set f := genInv (cdf μ)
  have : (fun u => A.indicator id (f u)) = (f ⁻¹' A).indicator f := by
    ext u
    by_cases h : f u ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ∈ f ⁻¹' A from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show u ∉ f ⁻¹' A from h)]
  rw [this, setIntegral_indicator (hmeas hA)]
  have hB : MeasurableSet (Ioo 0 1 ∩ f ⁻¹' A) := measurableSet_Ioo.inter (hmeas hA)
  have hvol : volume.real (Ioo 0 1 ∩ f ⁻¹' A) = (μ A).toReal := by
    rw [measure_eq_genInv μ hμ A hA, inter_comm]; rfl
  have := setIntegral_genInv_le hF hle _ hB inter_subset_left
  rw [hvol] at this
  refine this.trans (le_of_eq ?_)
  have h1 : 1 - (μ A).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := μ A)]
  rw [intervalIntegral.integral_of_le h1, integral_Ioc_eq_integral_Ioo]

/-- Rearrangement: every measurable strategy is dominated by the formulation (5) at its bidding
probabilities. -/
lemma uSb_le_uQb (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) {ε : ℝ}
    (hε : 0 < ε) {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    uSb μ ε s i ≤ uQb (cdf μ) ε (qS μ s) i := by
  rw [uSb_eq μ hμ hε s hs i]
  unfold uQb
  have := integral_top_le μ hμ _ (measurableSet_strat s hs (fun n => i ≤ n))
  rw [← one_sub_psum_qS μ s hs i, sub_sub_cancel] at this
  linarith

/-! ### Supergradient of (5) -/

lemma intervalIntegrable_genInv {F : ℝ → ℝ} (hF : GoodCDF F) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    IntervalIntegrable (genInv F) volume a b :=
  ((genInv_monotoneOn hF).mono (fun u hu => by
    rcases hu with ⟨_, h2⟩; exact (h2.trans (max_le ha hb)))).intervalIntegrable

lemma integral_genInv_diff_le {F : ℝ → ℝ} (hF : GoodCDF F) {S S' : ℝ} (hS : S ∈ Icc (0 : ℝ) 1)
    (hS' : S' ∈ Icc (0 : ℝ) 1) :
    (∫ u in S'..1, genInv F u) - (∫ u in S..1, genInv F u) ≤ genInv F S * (S - S') := by
  have hsub := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_genInv hF (a := S') (b := 1) hS'.2 le_rfl)
    (intervalIntegrable_genInv hF hS'.2 hS.2)
  -- ∫_{S'}^1 - ∫_{S'}^S = ∫_S^1
  have h3 : (∫ u in S'..1, genInv F u) - (∫ u in S..1, genInv F u) = ∫ u in S'..S, genInv F u := by
    linarith
  rw [h3]
  rcases le_total S' S with h | h
  · have := intervalIntegral.integral_mono_on h (intervalIntegrable_genInv hF hS'.2 hS.2)
      intervalIntegrable_const (fun u hu => genInv_mono hF hu.2 hS.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on h intervalIntegrable_const
      (intervalIntegrable_genInv hF hS.2 hS'.2) (fun u hu => genInv_mono hF hu.1 (hu.2.trans hS'.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    linarith

lemma sum_gradQ_mul {F : ℝ → ℝ} {ε : ℝ} {K : ℕ} (q : Fin (K + 1) → ℝ) (i : Fin (K + 1))
    (x : Fin (K + 1) → ℝ) :
    ∑ j, gradQ F ε q i j * x j = genInv F (psum q i.val) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), x j -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * x j := by
  unfold gradQ
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i ≤ j
  · rw [if_neg (by rw [Fin.le_iff_val_le_val] at h; omega), if_pos h]; ring
  · rw [if_pos (by rw [Fin.le_iff_val_le_val] at h; omega), if_neg h]; ring

lemma supergrad {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} {q q' : Fin (K + 1) → ℝ}
    (hq : q ∈ QSet K) (hq' : q' ∈ QSet K) (i : Fin (K + 1)) :
    uQb F ε q' i ≤ uQb F ε q i + ∑ j, gradQ F ε q i j * (q' j - q j) := by
  rw [sum_gradQ_mul]
  unfold uQb
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), (q' j - q j) =
      psum q i.val - psum q' i.val := by
    rw [Finset.sum_sub_distrib, sum_ge_eq hq', sum_ge_eq hq]; ring
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * (q' j - q j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q' j -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1, h2]
  have := integral_genInv_diff_le hF (psum_mem hq i.val) (psum_mem hq' i.val)
  linarith

/-! ### Revenue identity -/

lemma gradQ_zero {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ)
    (i : Fin (K + 1)) : gradQ F ε q i 0 = 0 := by
  unfold gradQ
  split_ifs with h
  · rfl
  · have : i.val = 0 := by simp only [Fin.val_zero] at h; omega
    rw [this, psum_zero, genInv_zero hF]; simp [bid]

lemma sum_gradQ_single {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ)
    (i : Fin (K + 1)) (x : Fin (K + 1) → ℝ) :
    ∑ j, gradQ F ε q i j * ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - x j) =
      -∑ j, gradQ F ε q i j * x j := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have : ∑ j, gradQ F ε q i j * (Pi.single 0 1 : Fin (K + 1) → ℝ) j = 0 := by
    rw [Finset.sum_eq_single (0 : Fin (K + 1))]
    · simp [gradQ_zero hF]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  rw [this]; ring

/-- `Rev(q | b_i) + ⟨∇u(q | F, b_i), q⟩ = F⁻(S_i)(1 − S_i) ≤ Myer(F)`. -/
lemma revQb_add_grad_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) {K : ℕ}
    {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    RevQb ε q i + ∑ j, gradQ (cdf μ) ε q i j * q j ≤ Myer (cdf μ) := by
  rw [sum_gradQ_mul, sum_ge_eq hq]
  unfold RevQb
  have h := mul_genInv_le_myer μ (1 - psum q i.val) (by linarith [psum_le_one hq i.val])
  rw [sub_sub_cancel] at h
  linarith

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical
namespace OLOBidRobust

/-! ### Continuous CDFs -/

lemma cdf_of_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) {x : ℝ}
    (hx : x < 0) : cdf μ x = 0 := by
  rw [cdf_eq_real]
  have : μ (Iic x) = 0 := measure_mono_null (fun v hv => by
      intro hv'; simp only [mem_Iic] at hv; linarith [hv'.1]) (measure_compl_Icc μ hμ)
  simp [Measure.real, this]

lemma F_genInv_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (hac : μ ≪ volume) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    cdf μ (genInv (cdf μ) y) = y := by
  have hF := goodCDF_cdf μ hμ
  refine le_antisymm ?_ (le_F_genInv hF hy.2)
  set c := genInv (cdf μ) y
  have hc := genInv_mem (cdf μ) y
  have hsing : (cdf μ).measure {c} = 0 := by
    rw [measure_cdf]; exact hac (Real.volume_singleton)
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hsing
  have hll : Function.leftLim (cdf μ) c ≤ y := by
    rw [Monotone.leftLim_eq_sSup (monotone_cdf μ)]
    refine csSup_le (nonempty_Iio.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_ge x 0 with h0 | h0
    · rw [cdf_of_neg μ hμ h0]; exact hy.1
    · exact ((lt_genInv_iff hF hy.2 ⟨h0, (le_of_lt hx).trans hc.2⟩).mp hx).le
  linarith

lemma genInv_lt_genInv_iff {F : ℝ → ℝ} (hF : GoodCDF F)
    (hcont : ∀ y ∈ Icc (0 : ℝ) 1, F (genInv F y) = y) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ≤ 1) : genInv F a < genInv F b ↔ a < b := by
  constructor
  · intro h; by_contra h'; exact absurd h (not_lt.mpr (genInv_mono hF (not_lt.mp h') ha.2))
  · intro h
    rw [lt_genInv_iff hF hb (genInv_mem F a), hcont a ha]; exact h

/-! ### The strategy `s_q` -/

lemma sQ_mono (F : ℝ → ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) : Monotone (sQ F q) := by
  intro v w hvw
  unfold sQ
  exact Finset.sup_mono (fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact lt_of_lt_of_le hi hvw)

lemma measurable_of_monotone_fin {K : ℕ} (f : ℝ → Fin (K + 1)) (hf : Monotone f) :
    Measurable f := by
  refine measurable_to_countable' (fun x => ?_)
  refine Set.OrdConnected.measurableSet ⟨fun a ha b hb c hc => ?_⟩
  simp only [mem_preimage, mem_singleton_iff] at ha hb ⊢
  exact le_antisymm (hb ▸ hf hc.2) (ha ▸ hf hc.1)

lemma measurable_sQ (F : ℝ → ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) : Measurable (sQ F q) :=
  measurable_of_monotone_fin _ (sQ_mono F q)

lemma sQ_ge_iff {F : ℝ → ℝ} (hF : GoodCDF F) (hcont : ∀ y ∈ Icc (0 : ℝ) 1, F (genInv F y) = y)
    {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : i ≤ sQ F q (genInv F u) ↔ psum q i.val < u := by
  by_cases hi : i = 0
  · subst hi; simp only [Fin.val_zero, psum_zero]; exact ⟨fun _ => hu.1, fun _ => Fin.zero_le _⟩
  have hbot : (⊥ : Fin (K + 1)) < i := by
    rw [Fin.bot_eq_zero]; exact Fin.pos_iff_ne_zero.mpr hi
  unfold sQ
  rw [Finset.le_sup_iff hbot]
  constructor
  · rintro ⟨b, hb, hib⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [genInv_lt_genInv_iff hF hcont (psum_mem hq b.val) hu.2.le] at hb
    exact lt_of_le_of_lt (psum_mono hq hib) hb
  · intro h
    refine ⟨i, ?_, le_rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [genInv_lt_genInv_iff hF hcont (psum_mem hq i.val) hu.2.le]

lemma sQ_eq_iff {F : ℝ → ℝ} (hF : GoodCDF F) (hcont : ∀ y ∈ Icc (0 : ℝ) 1, F (genInv F y) = y)
    {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (j : Fin (K + 1)) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    sQ F q (genInv F u) = j ↔ psum q j.val < u ∧ u ≤ psum q (j.val + 1) := by
  constructor
  · intro h
    refine ⟨(sQ_ge_iff hF hcont hq j hu).mp h.ge, ?_⟩
    by_contra h2
    push Not at h2
    by_cases hj : j.val + 1 ≤ K
    · have := (sQ_ge_iff hF hcont hq ⟨j.val + 1, by omega⟩ hu).mpr h2
      rw [h, Fin.le_iff_val_le_val] at this; simp at this
    · have : j.val = K := by omega
      rw [this, psum_top hq] at h2; linarith [hu.2]
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ ((sQ_ge_iff hF hcont hq j hu).mpr h1)
    by_contra h3
    push Not at h3
    have := (sQ_ge_iff hF hcont hq _ hu).mp (le_refl (sQ F q (genInv F u)))
    have h4 : psum q (j.val + 1) ≤ psum q (sQ F q (genInv F u)).val :=
      psum_mono hq (by rw [Fin.lt_iff_val_lt_val] at h3; omega)
    linarith

lemma volume_Ioc_inter_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    volume (Ioc a b ∩ Ioo 0 1) = ENNReal.ofReal (b - a) := by
  refine le_antisymm ?_ ?_
  · rw [← Real.volume_Ioc]; exact measure_mono inter_subset_left
  · rw [← Real.volume_Ioo]
    exact measure_mono (fun u hu => ⟨⟨hu.1, hu.2.le⟩, lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩)

lemma qS_sQ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
    {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) : qS μ (sQ (cdf μ) q) = q := by
  have hF := goodCDF_cdf μ hμ
  have hcont : ∀ y ∈ Icc (0 : ℝ) 1, cdf μ (genInv (cdf μ) y) = y := fun y hy =>
    F_genInv_eq μ hμ hac hy
  funext j
  unfold qS
  rw [measure_eq_genInv μ hμ _ (measurableSet_strat _ (measurable_sQ _ q) (fun n => n = j))]
  have : genInv (cdf μ) ⁻¹' {v | sQ (cdf μ) q v = j} ∩ Ioo 0 1 =
      Ioc (psum q j.val) (psum q (j.val + 1)) ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Ioc]
    constructor
    · rintro ⟨h, hu⟩; exact ⟨(sQ_eq_iff hF hcont hq j hu).mp h, hu⟩
    · rintro ⟨h, hu⟩; exact ⟨(sQ_eq_iff hF hcont hq j hu).mpr h, hu⟩
  rw [this, volume_Ioc_inter_Ioo (psum_nonneg hq _) (psum_mono hq (Nat.le_succ _))
    (psum_le_one hq _), psum_succ, add_sub_cancel_left, ENNReal.toReal_ofReal (hq.1 j)]

/-- Lemma 2 item 4 at a deterministic competing bid. -/
lemma uSb_sQ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    uSb μ ε (sQ (cdf μ) q) i = uQb (cdf μ) ε q i := by
  have hF := goodCDF_cdf μ hμ
  have hcont : ∀ y ∈ Icc (0 : ℝ) 1, cdf μ (genInv (cdf μ) y) = y := fun y hy =>
    F_genInv_eq μ hμ hac hy
  rw [uSb_eq μ hμ hε _ (measurable_sQ _ q) i, qS_sQ μ hμ hac hq]
  unfold uQb
  congr 1
  have hA : MeasurableSet {v | i ≤ sQ (cdf μ) q v} :=
    measurableSet_strat _ (measurable_sQ _ q) (fun n => i ≤ n)
  rw [integral_eq_genInv μ hμ _ (measurable_id.indicator hA).aestronglyMeasurable]
  have hS := psum_mem hq i.val
  rw [setIntegral_congr_fun measurableSet_Ioo (g := (Ioi (psum q i.val)).indicator (genInv (cdf μ)))
    (fun u hu => ?_)]
  · rw [setIntegral_indicator measurableSet_Ioi]
    have : Ioo (0 : ℝ) 1 ∩ Ioi (psum q i.val) = Ioo (psum q i.val) 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_le_of_lt hS.1 h1, h2⟩, h1⟩
    rw [this, intervalIntegral.integral_of_le hS.2, integral_Ioc_eq_integral_Ioo]
  · by_cases h : psum q i.val < u
    · rw [Set.indicator_of_mem (show genInv (cdf μ) u ∈ {v | i ≤ sQ (cdf μ) q v} from
        (sQ_ge_iff hF hcont hq i hu).mpr h), Set.indicator_of_mem (show u ∈ Ioi (psum q i.val) from h)]
      rfl
    · rw [Set.indicator_of_notMem (show genInv (cdf μ) u ∉ {v | i ≤ sQ (cdf μ) q v} from
        fun h' => h ((sQ_ge_iff hF hcont hq i hu).mp h')),
        Set.indicator_of_notMem (show u ∉ Ioi (psum q i.val) from h)]

lemma revSb_sQ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    RevSb μ ε (sQ (cdf μ) q) i = RevQb ε q i := by
  rw [revSb_eq_qS μ hε _ (measurable_sQ _ q) i, qS_sQ μ hμ hac hq]

lemma gradQ_abs_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hεK : ε ≤ 1 / K) (F : ℝ → ℝ)
    (q : Fin (K + 1) → ℝ) (i j : Fin (K + 1)) : |gradQ F ε q i j| ≤ 1 := by
  have hK : (K : ℝ) * ε ≤ 1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h]
    · have : (0 : ℝ) < K := by exact_mod_cast h
      rw [le_div_iff₀ this] at hεK; linarith
  have hb0 : 0 ≤ bid ε j := by unfold bid; positivity
  have hb1 : bid ε j ≤ 1 := by
    unfold bid
    have : ((j : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
    nlinarith
  have hg := genInv_mem F (psum q i.val)
  unfold gradQ
  split_ifs
  · simp
  · rw [abs_le]; constructor <;> linarith [hg.1, hg.2]

/-! ### Averages over the bid sequence -/

lemma eseq_add {K T : ℕ} (mu : (Fin T → Fin (K + 1)) → ℝ) (a b : (Fin T → Fin (K + 1)) → ℝ) :
    Eseq mu (fun hs => a hs + b hs) = Eseq mu a + Eseq mu b := by
  unfold Eseq; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma eseq_mono {K T : ℕ} {mu : (Fin T → Fin (K + 1)) → ℝ}
    (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1))) {a b : (Fin T → Fin (K + 1)) → ℝ}
    (h : ∀ hs, a hs ≤ b hs) : Eseq mu a ≤ Eseq mu b :=
  Finset.sum_le_sum (fun hs _ => mul_le_mul_of_nonneg_left (h hs) (hmu.1 hs))

lemma eseq_const {K T : ℕ} {mu : (Fin T → Fin (K + 1)) → ℝ}
    (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1))) (c : ℝ) : Eseq mu (fun _ => c) = c := by
  unfold Eseq; rw [← Finset.sum_mul, hmu.2, one_mul]

lemma sum_eseq {K T : ℕ} (mu : (Fin T → Fin (K + 1)) → ℝ)
    (a : Fin T → (Fin T → Fin (K + 1)) → ℝ) :
    ∑ t, Eseq mu (a t) = Eseq mu (fun hs => ∑ t, a t hs) := by
  unfold Eseq; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical
namespace OLOBidRobust

/-! ### Comparing the quantile integrals of two CDFs -/

/-- If `F₁ ≤ F₂ + η` on `[0, 1]`, then `∫_S^1 F₂⁻ ≤ ∫_S^1 F₁⁻ + η`. -/
lemma integral_genInv_shift {F₁ F₂ : ℝ → ℝ} (h₁ : GoodCDF F₁) (h₂ : GoodCDF F₂) {η : ℝ}
    (hη : 0 ≤ η) (hle : ∀ x ∈ Icc (0 : ℝ) 1, F₁ x ≤ F₂ x + η) {S : ℝ} (hS : S ∈ Icc (0 : ℝ) 1) :
    (∫ u in S..1, genInv F₂ u) ≤ (∫ u in S..1, genInv F₁ u) + η := by
  have hnn1 : 0 ≤ ∫ u in S..1, genInv F₁ u :=
    intervalIntegral.integral_nonneg hS.2 (fun u _ => (genInv_mem F₁ u).1)
  by_cases hSη : S + η ≤ 1
  · set ψ : ℝ → ℝ := fun v => if v ≤ 1 then genInv F₁ v else 1 with hψ
    have hψmono : Monotone ψ := by
      intro v w hvw
      simp only [hψ]
      by_cases hw : w ≤ 1
      · rw [if_pos (hvw.trans hw), if_pos hw]; exact genInv_mono h₁ hvw hw
      · rw [if_neg hw]; split_ifs
        · exact (genInv_mem F₁ v).2
        · exact le_rfl
    have hψle : ∀ v, ψ v ≤ 1 := fun v => by
      simp only [hψ]; split_ifs
      · exact (genInv_mem F₁ v).2
      · exact le_rfl
    have hψmono' : Monotone (fun u => ψ (u + η)) := fun a b hab => hψmono (by linarith)
    have hpt : ∀ u ∈ Icc S 1, genInv F₂ u ≤ ψ (u + η) := by
      intro u hu
      simp only [hψ]
      by_cases h : u + η ≤ 1
      · rw [if_pos h]
        refine genInv_le_of (genInv_mem F₁ (u + η)) ?_
        have := le_F_genInv h₁ h
        have := hle _ (genInv_mem F₁ (u + η))
        linarith
      · rw [if_neg h]; exact (genInv_mem F₂ u).2
    have step1 : (∫ u in S..1, genInv F₂ u) ≤ ∫ u in S..1, ψ (u + η) :=
      intervalIntegral.integral_mono_on hS.2 (intervalIntegrable_genInv h₂ hS.2 le_rfl)
        (hψmono'.intervalIntegrable) hpt
    rw [intervalIntegral.integral_comp_add_right (fun v => ψ v) η] at step1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hψmono.intervalIntegrable (μ := volume) (a := S + η) (b := 1))
      (hψmono.intervalIntegrable (μ := volume) (a := 1) (b := 1 + η))
    have hA : (∫ v in (S + η)..1, ψ v) = ∫ v in (S + η)..1, genInv F₁ v := by
      refine intervalIntegral.integral_congr (fun v hv => ?_)
      rw [uIcc_of_le hSη] at hv
      simp only [hψ, if_pos hv.2]
    have hB : (∫ v in (1 : ℝ)..(1 + η), ψ v) ≤ η := by
      have := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ 1 + η)
        (hψmono.intervalIntegrable)
        (intervalIntegrable_const : IntervalIntegrable (fun _ => (1 : ℝ)) volume 1 (1 + η))
        (fun v _ => hψle v)
      simpa using this
    have hC := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_genInv h₁ hS.2 hSη) (intervalIntegrable_genInv h₁ hSη le_rfl)
    have hD : 0 ≤ ∫ u in S..(S + η), genInv F₁ u :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => (genInv_mem F₁ u).1)
    linarith
  · have : (∫ u in S..1, genInv F₂ u) ≤ ∫ u in S..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hS.2 (intervalIntegrable_genInv h₂ hS.2 le_rfl)
        intervalIntegrable_const (fun u _ => (genInv_mem F₂ u).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith

lemma integral_genInv_close {F G : ℝ → ℝ} (hF : GoodCDF F) (hG : GoodCDF G) {η : ℝ}
    (hclose : ∀ x ∈ Icc (0 : ℝ) 1, |F x - G x| ≤ η) {S : ℝ} (hS : S ∈ Icc (0 : ℝ) 1) :
    |(∫ u in S..1, genInv F u) - ∫ u in S..1, genInv G u| ≤ η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hclose 0 ⟨le_rfl, zero_le_one⟩)
  have h1 := integral_genInv_shift hG hF hη (fun x hx => by
    have := abs_le.mp (hclose x hx); linarith) hS
  have h2 := integral_genInv_shift hF hG hη (fun x hx => by
    have := abs_le.mp (hclose x hx); linarith) hS
  rw [abs_le]; constructor <;> linarith

lemma integral_genInv_lip {F : ℝ → ℝ} (hF : GoodCDF F) {S S' : ℝ} (hS : S ≤ 1) (hS' : S' ≤ 1) :
    |(∫ u in S..1, genInv F u) - ∫ u in S'..1, genInv F u| ≤ |S - S'| := by
  have h := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_genInv hF hS hS')
    (intervalIntegrable_genInv hF hS' le_rfl)
  rw [← h, add_sub_cancel_right]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := S) (b := S') (C := 1)
    (f := genInv F) (fun x _ => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(genInv_mem F x).1, (genInv_mem F x).2])
  rw [Real.norm_eq_abs] at this
  rw [abs_sub_comm S S']; linarith

/-! ### Abel summation for the revenue -/

lemma revQb_abel (ε : ℝ) {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    RevQb ε q i = bid ε i * (1 - psum q i.val) +
      ε * ∑ k ∈ Finset.univ.filter (fun k : Fin (K + 1) => i < k), (1 - psum q k.val) := by
  unfold RevQb
  have hb : ∀ j : Fin (K + 1), i ≤ j → bid ε j = bid ε i +
      ε * ((Finset.univ.filter (fun k : Fin (K + 1) => i < k ∧ k ≤ j)).card : ℝ) := by
    intro j hij
    have : Finset.univ.filter (fun k : Fin (K + 1) => i < k ∧ k ≤ j) = Finset.Ioc i j := by
      ext k; simp
    rw [this, Fin.card_Ioc]
    unfold bid
    rw [Fin.le_iff_val_le_val] at hij
    push_cast [Nat.cast_sub hij]; ring
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q j
      = ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), (bid ε i * q j +
          ε * ∑ k ∈ Finset.univ.filter (fun k : Fin (K + 1) => i < k ∧ k ≤ j), q j) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hb j hj, Finset.sum_const, nsmul_eq_mul]; ring
    _ = bid ε i * ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), q j +
          ε * ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (K + 1) => i < k ∧ k ≤ j), q j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
        rw [sum_ge_eq hq]
        congr 2
        rw [Finset.sum_comm' (t' := Finset.univ.filter (fun k : Fin (K + 1) => i < k))
          (s' := fun k => Finset.univ.filter (fun j : Fin (K + 1) => k ≤ j))]
        · exact Finset.sum_congr rfl (fun k _ => sum_ge_eq hq k)
        · intro j k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, h2, h3⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨(lt_of_lt_of_le h2 h1).le, h2, h1⟩

lemma card_filter_gt {K : ℕ} (i : Fin (K + 1)) :
    (Finset.univ.filter (fun k : Fin (K + 1) => i < k)).card = K - i.val := by
  have : Finset.univ.filter (fun k : Fin (K + 1) => i < k) = Finset.Ioi i := by ext k; simp
  rw [this, Fin.card_Ioi]; omega

lemma revQb_lip {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hεK : ε ≤ 1 / K) {q q' : Fin (K + 1) → ℝ}
    (hq : q ∈ QSet K) (hq' : q' ∈ QSet K) (i : Fin (K + 1)) {D : ℝ}
    (hD : ∀ k : Fin (K + 1), |psum q k.val - psum q' k.val| ≤ D) :
    |RevQb ε q i - RevQb ε q' i| ≤ D := by
  have hK : (K : ℝ) * ε ≤ 1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp
    · have hK0 : (0 : ℝ) < K := by exact_mod_cast h
      rw [le_div_iff₀ hK0] at hεK; linarith
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  rw [revQb_abel ε hq, revQb_abel ε hq']
  set A := Finset.univ.filter (fun k : Fin (K + 1) => i < k)
  have heq : bid ε i * (1 - psum q i.val) + ε * ∑ k ∈ A, (1 - psum q k.val) -
      (bid ε i * (1 - psum q' i.val) + ε * ∑ k ∈ A, (1 - psum q' k.val)) =
      bid ε i * (psum q' i.val - psum q i.val) + ε * ∑ k ∈ A, (psum q' k.val - psum q k.val) := by
    have : ∑ k ∈ A, (psum q' k.val - psum q k.val) =
        ∑ k ∈ A, (1 - psum q k.val) - ∑ k ∈ A, (1 - psum q' k.val) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this]; ring
  rw [heq]
  have hbid : 0 ≤ bid ε i := by unfold bid; positivity
  have hsum : |∑ k ∈ A, (psum q' k.val - psum q k.val)| ≤ A.card * D := by
    calc _ ≤ ∑ k ∈ A, |psum q' k.val - psum q k.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ A, D := Finset.sum_le_sum (fun k _ => by rw [abs_sub_comm]; exact hD k)
      _ = A.card * D := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (A.card : ℝ) + i.val = K := by
    rw [card_filter_gt i]; have := i.isLt; push_cast [show i.val ≤ K by omega]; ring
  calc _ ≤ |bid ε i * (psum q' i.val - psum q i.val)| +
        |ε * ∑ k ∈ A, (psum q' k.val - psum q k.val)| := abs_add_le _ _
    _ = bid ε i * |psum q' i.val - psum q i.val| +
        ε * |∑ k ∈ A, (psum q' k.val - psum q k.val)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hbid, abs_of_pos hε]
    _ ≤ bid ε i * D + ε * (A.card * D) := by
        gcongr
        rw [abs_sub_comm]; exact hD i
    _ = (K : ℝ) * ε * D := by rw [← hcard]; unfold bid; ring
    _ ≤ 1 * D := by gcongr
    _ = D := one_mul D

lemma uQb_lip {F : ℝ → ℝ} (hF : GoodCDF F) {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hεK : ε ≤ 1 / K)
    {q q' : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (hq' : q' ∈ QSet K) (i : Fin (K + 1)) {D : ℝ}
    (hD : ∀ k : Fin (K + 1), |psum q k.val - psum q' k.val| ≤ D) :
    |uQb F ε q i - uQb F ε q' i| ≤ 2 * D := by
  have h1 := integral_genInv_lip hF (psum_le_one hq i.val) (psum_le_one hq' i.val)
  have h2 := revQb_lip hε hεK hq hq' i hD
  unfold RevQb at h2
  unfold uQb
  have h1' := h1.trans (hD i)
  rw [abs_le] at h1' h2 ⊢
  constructor <;> linarith

/-! ### Strategies built from an estimated CDF, evaluated under the true value distribution -/

lemma sQ_ge_iff' {H : ℝ → ℝ} (hH : GoodCDF H) {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K)
    (i : Fin (K + 1)) {v : ℝ} (hv : 0 < v) :
    i ≤ sQ H q v ↔ genInv H (psum q i.val) < v := by
  by_cases hi : i = 0
  · subst hi
    simp only [Fin.val_zero, psum_zero, genInv_zero hH]
    exact ⟨fun _ => hv, fun _ => Fin.zero_le _⟩
  have hbot : (⊥ : Fin (K + 1)) < i := by
    rw [Fin.bot_eq_zero]; exact Fin.pos_iff_ne_zero.mpr hi
  unfold sQ
  rw [Finset.le_sup_iff hbot]
  constructor
  · rintro ⟨b, hb, hib⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact lt_of_le_of_lt (genInv_mono hH (psum_mono hq hib) (psum_le_one hq _)) hb
  · intro h
    exact ⟨i, by simpa using h, le_rfl⟩

section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
include hμ hac

lemma cdf_zero_of_ac : cdf μ 0 = 0 := by
  have := F_genInv_eq μ hμ hac (y := 0) ⟨le_rfl, zero_le_one⟩
  rwa [genInv_zero (goodCDF_cdf μ hμ)] at this

lemma genInv_cdf_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < genInv (cdf μ) u :=
  (lt_genInv_iff (goodCDF_cdf μ hμ) hu.2.le ⟨le_rfl, zero_le_one⟩).mpr
    (by rw [cdf_zero_of_ac μ hμ hac]; exact hu.1)

lemma sQ_genInv_iff {G : ℝ → ℝ} (hG : GoodCDF G) {K : ℕ} {q : Fin (K + 1) → ℝ}
    (hq : q ∈ QSet K) (i : Fin (K + 1)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i ≤ sQ G q (genInv (cdf μ) u) ↔ cdf μ (genInv G (psum q i.val)) < u := by
  rw [sQ_ge_iff' hG hq i (genInv_cdf_pos μ hμ hac hu)]
  exact lt_genInv_iff (goodCDF_cdf μ hμ) hu.2.le (genInv_mem _ _)

lemma psum_qS_sQ {G : ℝ → ℝ} (hG : GoodCDF G) {K : ℕ} {q : Fin (K + 1) → ℝ}
    (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    psum (qS μ (sQ G q)) i.val = cdf μ (genInv G (psum q i.val)) := by
  have h1 := one_sub_psum_qS μ (sQ G q) (measurable_sQ G q) i
  set c := cdf μ (genInv G (psum q i.val)) with hc_def
  have hc : c ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  rw [measure_eq_genInv μ hμ _ (measurableSet_strat _ (measurable_sQ _ q) (fun n => i ≤ n))] at h1
  have : genInv (cdf μ) ⁻¹' {v | i ≤ sQ G q v} ∩ Ioo 0 1 = Ioc c 1 ∩ Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Ioc]
    constructor
    · rintro ⟨h, hu⟩; exact ⟨⟨(sQ_genInv_iff μ hμ hac hG hq i hu).mp h, hu.2.le⟩, hu⟩
    · rintro ⟨h, hu⟩; exact ⟨(sQ_genInv_iff μ hμ hac hG hq i hu).mpr h.1, hu⟩
  rw [this, volume_Ioc_inter_Ioo hc.1 hc.2 le_rfl,
    ENNReal.toReal_ofReal (by linarith [hc.2])] at h1
  linarith

lemma uSb_sQ_G {ε : ℝ} (hε : 0 < ε) {G : ℝ → ℝ} (hG : GoodCDF G) {K : ℕ}
    {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    uSb μ ε (sQ G q) i = uQb (cdf μ) ε (qS μ (sQ G q)) i := by
  rw [uSb_eq μ hμ hε _ (measurable_sQ _ q) i]
  unfold uQb
  congr 1
  rw [psum_qS_sQ μ hμ hac hG hq i]
  set c := cdf μ (genInv G (psum q i.val)) with hc_def
  have hS : c ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hA : MeasurableSet {v | i ≤ sQ G q v} :=
    measurableSet_strat _ (measurable_sQ _ q) (fun n => i ≤ n)
  rw [integral_eq_genInv μ hμ _ (measurable_id.indicator hA).aestronglyMeasurable]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := (Ioi c).indicator (genInv (cdf μ)))
    (fun u hu => ?_)]
  · rw [setIntegral_indicator measurableSet_Ioi]
    have : Ioo (0 : ℝ) 1 ∩ Ioi c = Ioo c 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_le_of_lt hS.1 h1, h2⟩, h1⟩
    rw [this, intervalIntegral.integral_of_le hS.2, integral_Ioc_eq_integral_Ioo]
  · by_cases h : c < u
    · rw [Set.indicator_of_mem (show genInv (cdf μ) u ∈ {v | i ≤ sQ G q v} from
        (sQ_genInv_iff μ hμ hac hG hq i hu).mpr h), Set.indicator_of_mem (show u ∈ Ioi c from h)]
      rfl
    · rw [Set.indicator_of_notMem (show genInv (cdf μ) u ∉ {v | i ≤ sQ G q v} from
        fun h' => h ((sQ_genInv_iff μ hμ hac hG hq i hu).mp h')),
        Set.indicator_of_notMem (show u ∉ Ioi c from h)]

end

/-! ### Per-round bounds for an estimated CDF -/

/-- An estimate `G` of the true CDF `F = cdf μ`: a good CDF on `[0, 1]` whose generalized inverse
overshoots by at most `a`, uniformly `η`-close to `F` on `[0, 1]`. -/
structure EstCDF (μ : Measure ℝ) (G : ℝ → ℝ) (a η : ℝ) : Prop where
  good : GoodCDF G
  inv_le : ∀ S ∈ Icc (0 : ℝ) 1, G (genInv G S) ≤ S + a
  close : ∀ x ∈ Icc (0 : ℝ) 1, |cdf μ x - G x| ≤ η

lemma est_gap {μ : Measure ℝ} {G : ℝ → ℝ} {a η : ℝ} (hE : EstCDF μ G a η) {S : ℝ}
    (hS : S ∈ Icc (0 : ℝ) 1) : |cdf μ (genInv G S) - S| ≤ η + a := by
  have h1 := le_F_genInv hE.good hS.2
  have h2 := hE.inv_le S hS
  have h3 := abs_le.mp (hE.close _ (genInv_mem G S))
  rw [abs_le]; constructor <;> linarith

section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
include hμ hac

lemma psum_qS_close {G : ℝ → ℝ} {a η : ℝ} (hE : EstCDF μ G a η) {K : ℕ}
    {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (k : Fin (K + 1)) :
    |psum (qS μ (sQ G q)) k.val - psum q k.val| ≤ η + a := by
  rw [psum_qS_sQ μ hμ hac hE.good hq k]
  exact est_gap hE (psum_mem hq k.val)

/-- Per-round utility bound: for every measurable strategy `s`,
`u(s | F, b_i) ≤ u(s_{q, G} | F, b_i) + ⟨∇u(q | G, b_i), q_s − q⟩ + 4η + 2a`. -/
lemma round_util {G : ℝ → ℝ} {a η : ℝ} (hE : EstCDF μ G a η) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hεK : ε ≤ 1 / K) {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (s : Strategy K)
    (hs : Measurable s) (i : Fin (K + 1)) :
    uSb μ ε s i ≤ uSb μ ε (sQ G q) i + ∑ j, gradQ G ε q i j * (qS μ s j - q j) +
      (4 * η + 2 * a) := by
  have hF := goodCDF_cdf μ hμ
  set q' := qS μ s
  have hq' : q' ∈ QSet K := qS_mem μ s hs
  have h1 : uSb μ ε s i ≤ uQb (cdf μ) ε q' i := uSb_le_uQb μ hμ hε s hs i
  have h2 : uQb (cdf μ) ε q' i ≤ uQb G ε q' i + η := by
    unfold uQb
    have := abs_le.mp (integral_genInv_close hF hE.good hE.close (psum_mem hq' i.val))
    linarith
  have h3 := supergrad hE.good ε hq hq' i
  have hq'' : qS μ (sQ G q) ∈ QSet K := qS_mem μ _ (measurable_sQ G q)
  have h4 : uSb μ ε (sQ G q) i = uQb (cdf μ) ε (qS μ (sQ G q)) i :=
    uSb_sQ_G μ hμ hac hε hE.good hq i
  have h5 := abs_le.mp (uQb_lip hF hε hεK hq'' hq i (psum_qS_close μ hμ hac hE hq))
  have h6 : uQb G ε q i ≤ uQb (cdf μ) ε q i + η := by
    unfold uQb
    have := abs_le.mp (integral_genInv_close hF hE.good hE.close (psum_mem hq i.val))
    linarith
  linarith [h5.1, h5.2]

/-- Per-round revenue bound:
`Rev(s_{q, G} | F, b_i) ≤ Myer(F) + ⟨∇u(q | G, b_i), q⁰ − q⟩ + 2(η + a)`. -/
lemma round_rev {G : ℝ → ℝ} {a η : ℝ} (hE : EstCDF μ G a η) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hεK : ε ≤ 1 / K) {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    RevSb μ ε (sQ G q) i ≤ Myer (cdf μ) +
      ∑ j, gradQ G ε q i j * ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - q j) + 2 * (η + a) := by
  have hq'' : qS μ (sQ G q) ∈ QSet K := qS_mem μ _ (measurable_sQ G q)
  rw [revSb_eq_qS μ hε _ (measurable_sQ G q) i, sum_gradQ_single hE.good]
  have h1 := abs_le.mp (revQb_lip hε hεK hq'' hq i (psum_qS_close μ hμ hac hE hq))
  have h2 : RevQb ε q i + ∑ j, gradQ G ε q i j * q j =
      genInv G (psum q i.val) * (1 - psum q i.val) := by
    rw [sum_gradQ_mul, sum_ge_eq hq]; unfold RevQb; ring
  set c := genInv G (psum q i.val)
  have hc := genInv_mem G (psum q i.val)
  have hmy : c * (1 - cdf μ c) ≤ Myer (cdf μ) :=
    le_csSup (myer_bdd μ) ⟨c, hc, rfl⟩
  have hgap := abs_le.mp (est_gap hE (psum_mem hq i.val))
  have h3 : c * (1 - psum q i.val) ≤ c * (1 - cdf μ c) + (η + a) := by
    have : c * (cdf μ c - psum q i.val) ≤ η + a := by
      have hηa : 0 ≤ η + a := (abs_nonneg _).trans (est_gap hE (psum_mem hq i.val))
      calc c * (cdf μ c - psum q i.val) ≤ c * (η + a) := by
            apply mul_le_mul_of_nonneg_left hgap.2 hc.1
        _ ≤ 1 * (η + a) := by apply mul_le_mul_of_nonneg_right hc.2 hηa
        _ = η + a := one_mul _
    nlinarith
  linarith [h1.1, h1.2]

end

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-! ### Piecewise-linear interpolation -/

/-- Knot order: strictly increasing abscissae, non-decreasing ordinates. -/
def KnotLt (a b : ℝ × ℝ) : Prop := a.1 < b.1 ∧ a.2 ≤ b.2

lemma pwLin_cons_cons (a b : ℝ × ℝ) (rest : List (ℝ × ℝ)) (x : ℝ) :
    pwLin (a :: b :: rest) x =
      if x ≤ b.1 then a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1) else pwLin (b :: rest) x := rfl

lemma pwLin_head (b : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (h : ∀ c ∈ rest.head?, b.1 ≤ c.1) : pwLin (b :: rest) b.1 = b.2 := by
  cases rest with
  | nil => rfl
  | cons c rest' =>
    rw [pwLin_cons_cons, if_pos (h c rfl)]
    simp

lemma pwLin_continuous : ∀ L : List (ℝ × ℝ), L.IsChain (fun a b => a.1 < b.1) →
    Continuous (pwLin L)
  | [], _ => continuous_const
  | [_], _ => continuous_const
  | a :: b :: rest, h => by
    have h' : (b :: rest).IsChain (fun a b => a.1 < b.1) := h.tail
    have ih := pwLin_continuous (b :: rest) h'
    have hab : a.1 < b.1 := (List.isChain_cons_cons.mp h).1
    have heq : pwLin (a :: b :: rest) = fun x =>
        if x ≤ b.1 then a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1) else pwLin (b :: rest) x :=
      funext (pwLin_cons_cons a b rest)
    rw [heq]
    refine Continuous.if_le (by fun_prop) ih continuous_id continuous_const (fun x hx => ?_)
    subst hx
    rw [pwLin_head b rest (fun c hc => ?_)]
    · field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
    · cases rest with
      | nil => simp at hc
      | cons c' rest' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
        subst hc
        exact (List.isChain_cons_cons.mp h').1.le

lemma lin_monotone {a b : ℝ × ℝ} (h : KnotLt a b) :
    Monotone (fun x : ℝ => a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1)) := by
  intro x y hxy
  have hd : 0 < b.1 - a.1 := sub_pos.mpr h.1
  have hn : 0 ≤ b.2 - a.2 := sub_nonneg.mpr h.2
  simp only
  gcongr

lemma pwLin_monotone : ∀ L : List (ℝ × ℝ), L.IsChain KnotLt → Monotone (pwLin L)
  | [], _ => monotone_const
  | [_], _ => monotone_const
  | a :: b :: rest, h => by
    have h' : (b :: rest).IsChain KnotLt := h.tail
    have ih := pwLin_monotone (b :: rest) h'
    have hab : KnotLt a b := (List.isChain_cons_cons.mp h).1
    have hlin := lin_monotone hab
    have hb : pwLin (b :: rest) b.1 = b.2 := by
      refine pwLin_head b rest (fun c hc => ?_)
      cases rest with
      | nil => simp at hc
      | cons c' rest' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
        subst hc
        exact (List.isChain_cons_cons.mp h').1.1.le
    have hlb : a.2 + (b.2 - a.2) * (b.1 - a.1) / (b.1 - a.1) = b.2 := by
      field_simp [ne_of_gt (sub_pos.mpr hab.1)]; ring
    intro x y hxy
    rw [pwLin_cons_cons, pwLin_cons_cons]
    by_cases hy : y ≤ b.1
    · rw [if_pos (hxy.trans hy), if_pos hy]; exact hlin hxy
    · rw [if_neg hy]
      by_cases hx : x ≤ b.1
      · rw [if_pos hx]
        calc _ ≤ a.2 + (b.2 - a.2) * (b.1 - a.1) / (b.1 - a.1) := hlin hx
          _ = pwLin (b :: rest) b.1 := by rw [hlb, hb]
          _ ≤ _ := ih (lt_of_not_ge hy).le
      · rw [if_neg hx]; exact ih hxy

lemma pwLin_knot : ∀ L : List (ℝ × ℝ), L.Pairwise (fun a b => a.1 < b.1) →
    ∀ p ∈ L, pwLin L p.1 = p.2
  | [], _, p, hp => by simp at hp
  | [a], _, p, hp => by simp at hp; subst hp; rfl
  | a :: b :: rest, h, p, hp => by
    have h' : (b :: rest).Pairwise (fun a b => a.1 < b.1) := h.of_cons
    have hab : a.1 < b.1 := List.rel_of_pairwise_cons h (by simp)
    rw [pwLin_cons_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [if_pos hab.le]; simp
    · by_cases hpb : p.1 ≤ b.1
      · -- then p = b
        have hpe : p = b := by
          rcases List.mem_cons.mp hp' with rfl | hp''
          · rfl
          · exact absurd hpb (not_le.mpr (List.rel_of_pairwise_cons h' hp''))
        subst hpe
        rw [if_pos le_rfl]
        field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
      · rw [if_neg hpb]; exact pwLin_knot (b :: rest) h' p hp'

lemma pairwise_isChain {R : ℝ × ℝ → ℝ × ℝ → Prop} : ∀ l : List (ℝ × ℝ), l.Pairwise R → l.IsChain R
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, h => List.isChain_cons_cons.mpr
      ⟨List.rel_of_pairwise_cons h (by simp), pairwise_isChain (b :: rest) h.of_cons⟩

/-! ### Sorted lists and counting -/

lemma sorted_getElem_le_iff : ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → ∀ (x : ℝ) (m : ℕ)
    (hm : m < l.length), l[m] ≤ x ↔ m < l.countP (fun v => decide (v ≤ x))
  | [], _, _, _, hm => by simp at hm
  | a :: l, h, x, m, hm => by
    have hl : l.Pairwise (· ≤ ·) := h.of_cons
    by_cases ha : a ≤ x
    · rw [List.countP_cons_of_pos (by simpa using ha)]
      cases m with
      | zero => simp [ha]
      | succ m =>
        simp only [List.getElem_cons_succ]
        rw [sorted_getElem_le_iff l hl x m (by simpa using hm)]
        omega
    · rw [List.countP_cons_of_neg (by simpa using ha)]
      have hz : l.countP (fun v => decide (v ≤ x)) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hbx
        exact ha ((List.rel_of_pairwise_cons h hb).trans (by simpa using hbx))
      rw [hz]
      simp only [Nat.not_lt_zero, iff_false, not_le]
      cases m with
      | zero => simpa using ha
      | succ m =>
        simp only [List.getElem_cons_succ]
        exact lt_of_lt_of_le (lt_of_not_ge ha) (List.rel_of_pairwise_cons h (List.getElem_mem _))

lemma countP_ofFn_eq_card {t : ℕ} (V : Fin t → ℝ) (x : ℝ) :
    (List.ofFn V).countP (fun v => decide (v ≤ x)) =
      (Finset.univ.filter (fun i => V i ≤ x)).card := by
  rw [← Multiset.coe_countP, ← Fin.univ_val_map, Multiset.countP_map]
  rfl

lemma orderStats_pairwise_le {t : ℕ} (V : Fin t → ℝ) : (orderStats V).Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (fun a b => by simpa using le_total a b) (List.ofFn V)
  exact this.imp (fun h => by simpa using h)

lemma orderStats_perm {t : ℕ} (V : Fin t → ℝ) : (orderStats V).Perm (List.ofFn V) :=
  List.mergeSort_perm _ _

lemma orderStats_length {t : ℕ} (V : Fin t → ℝ) : (orderStats V).length = t := by
  rw [(orderStats_perm V).length_eq, List.length_ofFn]

lemma orderStats_pairwise_lt {t : ℕ} (V : Fin t → ℝ) (hV : Function.Injective V) :
    (orderStats V).Pairwise (· < ·) := by
  have hnd : (orderStats V).Nodup := (orderStats_perm V).nodup_iff.mpr (List.nodup_ofFn.mpr hV)
  exact ((orderStats_pairwise_le V).and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

lemma mem_orderStats {t : ℕ} (V : Fin t → ℝ) {v : ℝ} (hv : v ∈ orderStats V) : ∃ i, V i = v := by
  rw [(orderStats_perm V).mem_iff, List.mem_ofFn] at hv
  simpa using hv

lemma countP_orderStats {t : ℕ} (V : Fin t → ℝ) (x : ℝ) :
    (orderStats V).countP (fun v => decide (v ≤ x)) =
      (Finset.univ.filter (fun i => V i ≤ x)).card := by
  rw [(orderStats_perm V).countP_eq, countP_ofFn_eq_card]

/-! ### The interpolation knots -/

lemma interpKnots_pairwise {t : ℕ} (V : Fin t → ℝ) (hV : SamplesGood V) :
    (interpKnots V).Pairwise KnotLt := by
  have hs := orderStats_pairwise_lt V hV.1
  have hlen := orderStats_length V
  have hmem : ∀ v ∈ orderStats V, v ∈ Ioo (0 : ℝ) 1 := fun v hv => by
    obtain ⟨i, rfl⟩ := mem_orderStats V hv; exact hV.2 i
  set M := (orderStats V).mapIdx (fun l v => (v, ((l : ℝ) + 1 / 2) / t))
  have hMmem : ∀ p ∈ M, p.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_mapIdx.mp hp
    have ht : (0 : ℝ) < t := by
      have : 0 < t := by rw [← hlen]; exact lt_of_le_of_lt (Nat.zero_le _) hl
      exact_mod_cast this
    have hl' : (l : ℝ) + 1 ≤ t := by rw [← hlen]; exact_mod_cast hl
    refine ⟨hmem _ (List.getElem_mem _), by positivity, ?_⟩
    rw [div_le_one ht]; linarith
  have hM : M.Pairwise KnotLt := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [M, List.getElem_mapIdx, KnotLt]
    rw [List.length_mapIdx] at hi hj
    refine ⟨List.pairwise_iff_getElem.mp hs i j hi hj hij, ?_⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    gcongr
  unfold interpKnots
  refine List.Pairwise.cons ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have := hMmem p hp; exact ⟨this.1.1, this.2.1⟩
    · simp at hp; subst hp; exact ⟨zero_lt_one, zero_le_one⟩
  · refine List.pairwise_append.mpr ⟨hM, List.pairwise_singleton _ _, ?_⟩
    intro p hp q hq
    simp at hq; subst hq
    have := hMmem p hp
    exact ⟨this.1.2, this.2.2⟩

lemma mem_interpKnots_zero {t : ℕ} (V : Fin t → ℝ) : ((0 : ℝ), (0 : ℝ)) ∈ interpKnots V := by
  simp [interpKnots]

lemma mem_interpKnots_one {t : ℕ} (V : Fin t → ℝ) : ((1 : ℝ), (1 : ℝ)) ∈ interpKnots V := by
  simp [interpKnots]

lemma mem_interpKnots_mid {t : ℕ} (V : Fin t → ℝ) (m : ℕ) (hm : m < (orderStats V).length) :
    ((orderStats V)[m], ((m : ℝ) + 1 / 2) / t) ∈ interpKnots V := by
  unfold interpKnots
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  exact List.mem_mapIdx.mpr ⟨m, hm, rfl⟩

/-! ### The interpolated empirical CDF -/

lemma tildeF_monotone {t : ℕ} (V : Fin t → ℝ) : Monotone (tildeF V) := by
  unfold tildeF
  by_cases h : SamplesGood V
  · simp only [if_pos h]
    exact pwLin_monotone _ (pairwise_isChain _ (interpKnots_pairwise V h))
  · simp only [if_neg h]; exact monotone_id

lemma tildeF_continuous {t : ℕ} (V : Fin t → ℝ) : Continuous (tildeF V) := by
  unfold tildeF
  by_cases h : SamplesGood V
  · simp only [if_pos h]
    exact pwLin_continuous _ (pairwise_isChain _ ((interpKnots_pairwise V h).imp (fun h => h.1)))
  · simp only [if_neg h]; exact continuous_id

lemma tildeF_zero {t : ℕ} (V : Fin t → ℝ) : tildeF V 0 = 0 := by
  unfold tildeF
  by_cases h : SamplesGood V
  · simp only [if_pos h]
    exact pwLin_knot _ ((interpKnots_pairwise V h).imp (fun h => h.1)) _ (mem_interpKnots_zero V)
  · simp only [if_neg h]

lemma tildeF_one {t : ℕ} (V : Fin t → ℝ) : tildeF V 1 = 1 := by
  unfold tildeF
  by_cases h : SamplesGood V
  · simp only [if_pos h]
    exact pwLin_knot _ ((interpKnots_pairwise V h).imp (fun h => h.1)) _ (mem_interpKnots_one V)
  · simp only [if_neg h]

/-- `|F̃_t(x) − F_t(x)| ≤ 1/(2t)` on `[0, 1]` (p. 15). -/
lemma tildeF_empCDF {t : ℕ} (ht : 1 ≤ t) (V : Fin t → ℝ) (hV : SamplesGood V) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |tildeF V x - empCDF V x| ≤ 1 / (2 * t) := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hP := interpKnots_pairwise V hV
  have hP1 : (interpKnots V).Pairwise (fun a b => a.1 < b.1) := hP.imp (fun h => h.1)
  have hmono := pwLin_monotone _ (pairwise_isChain _ hP)
  have hlen := orderStats_length V
  set N := (Finset.univ.filter (fun i => V i ≤ x)).card with hN
  have hNt : N ≤ t := by
    calc N ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
      _ = t := Finset.card_fin t
  have hemp : empCDF V x = (N : ℝ) / t := by unfold empCDF; rw [← hN]; ring
  have hcount := countP_orderStats V x
  simp only [tildeF, if_pos hV]
  rw [hemp, abs_le]
  constructor
  · -- lower bound
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · have : pwLin (interpKnots V) 0 ≤ pwLin (interpKnots V) x := hmono hx.1
      rw [pwLin_knot _ hP1 _ (mem_interpKnots_zero V)] at this
      rw [h0]; simp only [Nat.cast_zero, zero_div]
      have : 0 < 1 / (2 * (t : ℝ)) := by positivity
      linarith
    · have hm : N - 1 < (orderStats V).length := by omega
      have hle : (orderStats V)[N - 1] ≤ x := by
        rw [sorted_getElem_le_iff _ (orderStats_pairwise_le V) x (N - 1) hm, hcount]; omega
      have := hmono hle
      rw [pwLin_knot _ hP1 _ (mem_interpKnots_mid V (N - 1) hm)] at this
      have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hc] at this
      have : (N : ℝ) / t - 1 / (2 * t) = ((N : ℝ) - 1 + 1 / 2) / t := by field_simp; ring
      linarith
  · -- upper bound
    rcases lt_or_eq_of_le hNt with hlt | heq
    · have hm : N < (orderStats V).length := by omega
      have hgt : x < (orderStats V)[N] := by
        rw [← not_le, sorted_getElem_le_iff _ (orderStats_pairwise_le V) x N hm, hcount]
        exact lt_irrefl N
      have := hmono hgt.le
      rw [pwLin_knot _ hP1 _ (mem_interpKnots_mid V N hm)] at this
      have : ((N : ℝ) + 1 / 2) / t = (N : ℝ) / t + 1 / (2 * t) := by field_simp
      linarith
    · have := hmono hx.2
      rw [pwLin_knot _ hP1 _ (mem_interpKnots_one V)] at this
      rw [heq, div_self (ne_of_gt htr)]
      have : 0 < 1 / (2 * (t : ℝ)) := by positivity
      linarith

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- The prefix map `V ↦ (V_1, …, V_t)` on sample vectors of length `T ≥ t`. -/
def prefixMap (T t : ℕ) (V : Fin T → ℝ) : Fin t → ℝ := fun i => vExt V i.val

lemma prefixMap_apply {T t : ℕ} (htT : t ≤ T) (V : Fin T → ℝ) (i : Fin t) :
    prefixMap T t V i = V ⟨i.val, lt_of_lt_of_le i.isLt htT⟩ := by
  simp [prefixMap, vExt, lt_of_lt_of_le i.isLt htT]

lemma measurable_prefixMap {T t : ℕ} (htT : t ≤ T) : Measurable (prefixMap T t) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  have : (fun V : Fin T → ℝ => prefixMap T t V i) =
      fun V => V ⟨i.val, lt_of_lt_of_le i.isLt htT⟩ := funext (fun V => prefixMap_apply htT V i)
  rw [this]; exact measurable_pi_apply _

/-- The first `t` coordinates of an i.i.d. sample of length `T ≥ t` are an i.i.d. sample of
length `t`. -/
lemma map_prefixMap (μ : Measure ℝ) [IsProbabilityMeasure μ] {T t : ℕ} (htT : t ≤ T) :
    (Measure.pi (fun _ : Fin T => μ)).map (prefixMap T t) = Measure.pi (fun _ : Fin t => μ) := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (measurable_prefixMap htT) (MeasurableSet.univ_pi hs)]
  set s' : Fin T → Set ℝ := fun k => if h : k.val < t then s ⟨k.val, h⟩ else univ
  have hpre : prefixMap T t ⁻¹' (univ.pi s) = univ.pi s' := by
    ext V
    simp only [mem_preimage, mem_univ_pi, s']
    constructor
    · intro h k
      split_ifs with hk
      · have := h ⟨k.val, hk⟩
        rwa [prefixMap_apply htT] at this
      · exact mem_univ _
    · intro h i
      have := h ⟨i.val, lt_of_lt_of_le i.isLt htT⟩
      rw [dif_pos i.isLt] at this
      rw [prefixMap_apply htT]; exact this
  rw [hpre, Measure.pi_pi]
  set g : ℕ → ENNReal := fun k => if h : k < t then μ (s ⟨k, h⟩) else 1
  have h1 : ∏ k : Fin T, μ (s' k) = ∏ k : Fin T, g k.val := by
    refine Finset.prod_congr rfl (fun k _ => ?_)
    simp only [s', g]
    split_ifs <;> simp
  have h2 : ∏ i : Fin t, μ (s i) = ∏ i : Fin t, g i.val := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [g, i.isLt]
  rw [h1, h2, Fin.prod_univ_eq_prod_range g T, Fin.prod_univ_eq_prod_range g t]
  symm
  refine Finset.prod_subset (Finset.range_subset_range.mpr htT) (fun k _ hk => ?_)
  simp only [Finset.mem_range, not_lt] at hk
  simp [g, not_lt.mpr hk]

lemma pi_eval_preimage (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℕ} (i : Fin T) (A : Set ℝ)
    (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin T => μ) {V | V i ∈ A} = μ A := by
  have := (measurePreserving_eval (fun _ : Fin T => μ) i).measure_preimage hA.nullMeasurableSet
  exact this

lemma pi_eq_null (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ ≪ volume) {T : ℕ}
    {i j : Fin T} (hij : i ≠ j) :
    Measure.pi (fun _ : Fin T => μ) {V | V i = V j} = 0 := by
  set P := Measure.pi (fun _ : Fin T => μ)
  have hind : iIndepFun (fun k (V : Fin T → ℝ) => V k) P :=
    iIndepFun_pi (X := fun _ (x : ℝ) => x) (fun _ => aemeasurable_id)
  have hij' := hind.indepFun hij
  have hmi : Measurable (fun V : Fin T → ℝ => V i) := measurable_pi_apply i
  have hmj : Measurable (fun V : Fin T → ℝ => V j) := measurable_pi_apply j
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hmi.aemeasurable hmj.aemeasurable).mp hij'
  have hei : P.map (fun V : Fin T → ℝ => V i) = μ :=
    (measurePreserving_eval (fun _ : Fin T => μ) i).map_eq
  have hej : P.map (fun V : Fin T → ℝ => V j) = μ :=
    (measurePreserving_eval (fun _ : Fin T => μ) j).map_eq
  rw [hei, hej] at hmap
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : {V : Fin T → ℝ | V i = V j} = (fun V : Fin T → ℝ => (V i, V j)) ⁻¹' {p | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply (hmi.prodMk hmj) hD, hmap, Measure.prod_apply hD]
  have : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [this]; exact hac (Real.volume_singleton)
  simp only [this, lintegral_zero]

lemma mu_compl_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (hac : μ ≪ volume) : μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Ioo (0 : ℝ) 1)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ ({0} ∪ {1}) := by
    intro x hx
    simp only [mem_compl_iff, mem_Ioo, not_and, not_lt] at hx
    simp only [mem_union, mem_compl_iff, mem_Icc, not_and, not_le, mem_singleton_iff]
    by_cases h0 : x ≤ 0
    · by_cases h0' : x = 0
      · right; left; exact h0'
      · left; intro h; exact absurd (le_antisymm h0 h) h0'
    · have := hx (lt_of_not_ge h0)
      by_cases h1 : x = 1
      · right; right; exact h1
      · left; intro _; exact lt_of_le_of_ne this (Ne.symm h1)
  refine measure_mono_null hsub (measure_union_null ?_ (measure_union_null ?_ ?_))
  · rw [prob_compl_eq_one_sub measurableSet_Icc, hμ, tsub_self]
  · exact hac Real.volume_singleton
  · exact hac Real.volume_singleton

/-- With an absolutely continuous `μ` concentrated on `[0, 1]`, an i.i.d. sample is a.s. made of
distinct points of `(0, 1)`. -/
lemma pi_not_samplesGood (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (hac : μ ≪ volume) (T : ℕ) :
    Measure.pi (fun _ : Fin T => μ) {V | ¬ SamplesGood V} = 0 := by
  have hsub : {V : Fin T → ℝ | ¬ SamplesGood V} ⊆
      (⋃ i : Fin T, ⋃ j : Fin T, ⋃ (_ : i ≠ j), {V | V i = V j}) ∪
        ⋃ i : Fin T, {V | V i ∈ (Ioo (0 : ℝ) 1)ᶜ} := by
    intro V hV
    simp only [SamplesGood, not_and_or, Function.Injective, not_forall] at hV
    simp only [mem_union, mem_iUnion, mem_setOf_eq, mem_compl_iff]
    rcases hV with ⟨i, j, hij, hne⟩ | ⟨i, hi⟩
    · left; exact ⟨i, j, fun h => hne (by rw [h]), hij⟩
    · right; exact ⟨i, hi⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null (fun i => measure_iUnion_null (fun j => measure_iUnion_null
      (fun hij => pi_eq_null μ hac hij)))
  · refine measure_iUnion_null (fun i => ?_)
    rw [pi_eval_preimage μ i _ measurableSet_Ioo.compl]
    exact mu_compl_Ioo μ hμ hac

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical
namespace OLOBidRobust

/-! ### The dominated estimate `F̂_t` -/

lemma hatF_of_mem {t : ℕ} (V : Fin t → ℝ) (a : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hatF V a x = min 1 (tildeF V x + a) := by
  unfold hatF; rw [if_neg (not_lt.mpr hx.1), if_pos hx.2]

lemma hatF_zero {t : ℕ} (V : Fin t → ℝ) (a : ℝ) : hatF V a 0 = min 1 a := by
  rw [hatF_of_mem V a ⟨le_rfl, zero_le_one⟩, tildeF_zero, zero_add]

lemma hatF_goodCDF {t : ℕ} (V : Fin t → ℝ) {a : ℝ} (ha : 0 ≤ a) : GoodCDF (hatF V a) where
  mono := by
    intro x hx y hy hxy
    rw [hatF_of_mem V a hx, hatF_of_mem V a hy]
    exact min_le_min_left 1 (by linarith [tildeF_monotone V hxy])
  rc := by
    intro x hx
    have hc : Continuous (fun y => min 1 (tildeF V y + a)) := by
      have := tildeF_continuous V; fun_prop
    refine (hc.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
      (hatF_of_mem V a ⟨hx.1, hx.2.le⟩)
    have : Ico x 1 ∈ nhdsWithin x (Ici x) := Ico_mem_nhdsGE hx.2
    filter_upwards [this] with y hy
    exact hatF_of_mem V a ⟨hx.1.trans hy.1, hy.2.le⟩
  zero_le := by rw [hatF_zero]; exact le_min zero_le_one ha
  one := by
    rw [hatF_of_mem V a ⟨zero_le_one, le_rfl⟩, tildeF_one]
    exact min_eq_left (by linarith)

lemma hatF_continuousOn {t : ℕ} (V : Fin t → ℝ) (a : ℝ) :
    ContinuousOn (hatF V a) (Icc 0 1) := by
  have hc : Continuous (fun y => min 1 (tildeF V y + a)) := by
    have := tildeF_continuous V; fun_prop
  exact hc.continuousOn.congr (fun x hx => hatF_of_mem V a hx)

/-- For a good CDF continuous on `[0, 1]`, `G(G⁻(S)) ≤ max {S, G(0)}`. -/
lemma genInv_cont_le {G : ℝ → ℝ} (hG : GoodCDF G) (hc : ContinuousOn G (Icc 0 1)) {S : ℝ}
    (hS : S ≤ 1) : G (genInv G S) ≤ max S (G 0) := by
  set c := genInv G S
  have hcm := genInv_mem G S
  rcases eq_or_lt_of_le hcm.1 with h0 | hpos
  · rw [show c = 0 from h0.symm]; exact le_max_right _ _
  · refine le_max_of_le_left ?_
    have hcl : c ∈ closure (Ico (0 : ℝ) c) := by
      rw [closure_Ico (ne_of_lt hpos)]; exact ⟨hpos.le, le_rfl⟩
    have hcw : ContinuousWithinAt G (Ico 0 c) c :=
      (hc c hcm).mono (fun y hy => ⟨hy.1, hy.2.le.trans hcm.2⟩)
    refine hcw.closure_le hcl continuousWithinAt_const (fun y hy => ?_)
    exact ((lt_genInv_iff hG hS ⟨hy.1, hy.2.le.trans hcm.2⟩).mp hy.2).le

lemma hatF_inv_le {t : ℕ} (V : Fin t → ℝ) {a : ℝ} (ha : 0 ≤ a) {S : ℝ}
    (hS : S ∈ Icc (0 : ℝ) 1) : hatF V a (genInv (hatF V a) S) ≤ S + a := by
  have := genInv_cont_le (hatF_goodCDF V ha) (hatF_continuousOn V a) hS.2
  rw [hatF_zero] at this
  refine this.trans (max_le (by linarith) ((min_le_right _ _).trans (by linarith [hS.1])))

/-- On the DKW event, `F ≤ F̂_t ≤ F + 2α` on `[0, 1]`. -/
lemma hatF_close {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℕ} (ht : 1 ≤ t)
    (V : Fin t → ℝ) (hV : SamplesGood V) {ε : ℝ}
    (hdkw : ∀ x, |empCDF V x - cdf μ x| ≤ ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cdf μ x ≤ hatF V (ε + 1 / (2 * t)) x ∧
      hatF V (ε + 1 / (2 * t)) x ≤ cdf μ x + 2 * (ε + 1 / (2 * t)) := by
  have h1 := abs_le.mp (tildeF_empCDF ht V hV hx)
  have h2 := abs_le.mp (hdkw x)
  rw [hatF_of_mem V _ hx]
  constructor
  · exact le_min (cdf_le_one μ x) (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma estCDF_hatF {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℕ} (ht : 1 ≤ t)
    (V : Fin t → ℝ) (hV : SamplesGood V) {ε : ℝ} (hε : 0 ≤ ε)
    (hdkw : ∀ x, |empCDF V x - cdf μ x| ≤ ε) :
    EstCDF μ (hatF V (ε + 1 / (2 * t))) (ε + 1 / (2 * t)) (2 * (ε + 1 / (2 * t))) where
  good := hatF_goodCDF V (by positivity)
  inv_le := fun S hS => hatF_inv_le V (by positivity) hS
  close := fun x hx => by
    have := hatF_close ht V hV hdkw hx
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-! ### The DKW event -/

/-- `ε(t, β) = sqrt(log(2/β)/(2t))`. -/
noncomputable def dkwEps (t : ℕ) (β : ℝ) : ℝ := Real.sqrt (Real.log (2 / β) / (2 * t))

lemma alpha_eq (t : ℕ) (β : ℝ) : alpha t β = dkwEps t β + 1 / (2 * t) := rfl

/-- The DKW failure event for a sample of length `t`. -/
def dkwBad (μ : Measure ℝ) (t : ℕ) (ε : ℝ) : Set (Fin t → ℝ) :=
  {ω | ∃ x : ℝ, ε < |((Finset.univ.filter (fun j => ω j ≤ x)).card : ℝ) / (t : ℝ) - cdf μ x|}

lemma dkwEps_pos {t : ℕ} (ht : 1 ≤ t) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < dkwEps t β := by
  unfold dkwEps
  have : (1 : ℝ) < 2 / β := by rw [lt_div_iff₀ hβ0]; linarith
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  exact Real.sqrt_pos.mpr (div_pos (Real.log_pos this) (by positivity))

lemma pi_dkwBad_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℕ} (ht : 1 ≤ t) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Measure.pi (fun _ : Fin t => μ) (dkwBad μ t (dkwEps t β)) ≤ ENNReal.ofReal β := by
  have h := OfflineCensoredPricing.Identifiability.lemma_A_2 μ t (dkwEps_pos ht hβ0 hβ1)
  refine h.trans (le_of_eq ?_)
  congr 1
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 ≤ Real.log (2 / β) / (2 * t) := by
    have : (1 : ℝ) < 2 / β := by rw [lt_div_iff₀ hβ0]; linarith
    exact div_nonneg (Real.log_pos this).le (by positivity)
  unfold dkwEps
  rw [Real.sq_sqrt hlog]
  have : -(2 * (t : ℝ) * (Real.log (2 / β) / (2 * t))) = -Real.log (2 / β) := by
    field_simp
  rw [this, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

lemma empCDF_eq_card {t : ℕ} (V : Fin t → ℝ) (x : ℝ) :
    empCDF V x = ((Finset.univ.filter (fun j => V j ≤ x)).card : ℝ) / (t : ℝ) := by
  unfold empCDF; ring

lemma not_dkwBad {μ : Measure ℝ} {t : ℕ} {ε : ℝ} {V : Fin t → ℝ} (hV : V ∉ dkwBad μ t ε) :
    ∀ x, |empCDF V x - cdf μ x| ≤ ε := by
  intro x
  by_contra h
  exact hV ⟨x, by rw [← empCDF_eq_card]; exact lt_of_not_ge h⟩

lemma prob_compl_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Set Ω) {δ : ℝ} (hδ : 0 ≤ δ) (hB : P B ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1 - δ) ≤ P (toMeasurable P B)ᶜ := by
  rw [prob_compl_eq_one_sub (measurableSet_toMeasurable P B), measure_toMeasurable,
    ENNReal.ofReal_sub _ hδ, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hB 1

/-- Lemma 3 (with the corrected first branch of (8)). -/
theorem lemma3_main (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (hac : μ ≪ volume) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ G : Set (Fin t → ℝ), MeasurableSet G ∧
      ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin t => μ) G ∧
      ∀ V ∈ G, SamplesGood V ∧
        (∀ x ∈ Icc (0 : ℝ) 1, |cdf μ x - hatF V (alpha t δ) x| ≤ 2 * alpha t δ) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, cdf μ x ≤ hatF V (alpha t δ) x) ∧
        (∀ x ∈ Icc (0 : ℝ) (alpha t δ),
          hatF V (alpha t δ) (genInv (hatF V (alpha t δ)) x) = min (alpha t δ) 1) ∧
        (∀ x ∈ Icc (alpha t δ) 1,
          hatF V (alpha t δ) (genInv (hatF V (alpha t δ)) x) = x) := by
  set P := Measure.pi (fun _ : Fin t => μ)
  set B := {V : Fin t → ℝ | ¬ SamplesGood V} ∪ dkwBad μ t (dkwEps t δ)
  have hB : P B ≤ ENNReal.ofReal δ := by
    refine (measure_union_le _ _).trans ?_
    rw [pi_not_samplesGood μ hμ hac t, zero_add]
    exact pi_dkwBad_le μ ht hδ0 hδ1
  refine ⟨(toMeasurable P B)ᶜ, (measurableSet_toMeasurable P B).compl,
    prob_compl_ge P B hδ0.le hB, fun V hV => ?_⟩
  have hVB : V ∉ B := fun h => hV (subset_toMeasurable P B h)
  simp only [B, mem_union, mem_setOf_eq, not_or, not_not] at hVB
  obtain ⟨hgood, hdkw⟩ := hVB
  have hd := not_dkwBad hdkw
  have hεpos := dkwEps_pos ht hδ0 hδ1
  rw [show alpha t δ = dkwEps t δ + 1 / (2 * t) from rfl]
  set a := dkwEps t δ + 1 / (2 * t) with ha_def
  have ha : 0 ≤ a := by positivity
  have hG := hatF_goodCDF V ha
  refine ⟨hgood, fun x hx => ?_, fun x hx => (hatF_close ht V hgood hd hx).1, ?_, ?_⟩
  · have := hatF_close ht V hgood hd hx
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · intro x hx
    by_cases hx1 : x ≤ 1
    · have h0 : genInv (hatF V a) x = 0 := by
        refine le_antisymm (genInv_le_of ⟨le_rfl, zero_le_one⟩ ?_) (genInv_mem _ _).1
        rw [hatF_zero]; exact le_min hx1 hx.2
      rw [h0, hatF_zero, min_comm]
    · have h0 : genInv (hatF V a) x = 0 := by
        unfold genInv
        have : {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ x ≤ hatF V a v} = ∅ := by
          ext v; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hv hxv
          have : hatF V a v ≤ 1 := by rw [hatF_of_mem V a hv]; exact min_le_left _ _
          linarith
        rw [this, Real.sInf_empty]
      rw [h0, hatF_zero, min_comm]
  · intro x hx
    refine le_antisymm ?_ (le_F_genInv hG hx.2)
    have := genInv_cont_le hG (hatF_continuousOn V a) hx.2
    rw [hatF_zero] at this
    exact this.trans (max_le le_rfl ((min_le_right _ _).trans hx.1))

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

lemma oloHist_eq {K : ℕ} (ALG : OLOAlg K) (fb : ℕ → (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ)
    (n : ℕ) : oloHist ALG fb n = List.ofFn (fun i : Fin n => fb i (oloPlay ALG fb i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oloHist, List.ofFn_succ_last]
    simp only [Fin.coe_castSucc, Fin.val_last]
    congr 1

/-- The OLO regret bound applied to the feedback the algorithm itself generates. -/
lemma olo_regret {K T : ℕ} (ALG : OLOAlg K) {B : ℝ} (hB : HasRegretBound ALG T B)
    (fb : ℕ → (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ)
    (hfb : ∀ t : Fin T, ∀ j, |fb t (oloPlay ALG fb t) j| ≤ 1)
    (q : Fin (K + 1) → ℝ) (hq : q ∈ stdSimplex ℝ (Fin (K + 1))) :
    ∑ t : Fin T, ∑ j, fb t (oloPlay ALG fb t) j * (q j - oloPlay ALG fb t j) ≤ B := by
  have := hB (fun t => fb t (oloPlay ALG fb t)) hfb q hq
  convert this using 4 with t _ j
  rw [oloPlay, oloHist_eq]

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical

namespace OLOBidRobust

/-! ### Summing the confidence radii -/

lemma sum_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have ha2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
    have hab : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have key : 2 * Real.sqrt (n : ℝ) + 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * Real.sqrt ((n : ℝ) + 1) := by
      rw [← sub_nonneg]
      have : 2 * Real.sqrt ((n : ℝ) + 1) - (2 * Real.sqrt (n : ℝ) + 1 / Real.sqrt ((n : ℝ) + 1)) =
          (2 * Real.sqrt ((n : ℝ) + 1) * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) - 1) /
            Real.sqrt ((n : ℝ) + 1) := by
        field_simp; ring
      rw [this]
      apply div_nonneg _ ha.le
      nlinarith
    push_cast
    linarith

/-- `∑_{t=1}^T α(t, δ/T) ≤ 4 √(T log(T/δ))`. -/
lemma sum_alpha_le {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ t : Fin T, alpha (t.val + 1) (δ / T) ≤ 4 * Real.sqrt (T * Real.log (T / δ)) := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  set L := Real.log (T / δ) with hL
  have hTd : (2 : ℝ) ≤ T / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hTd
  have hlog2' : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hsL : (1 / 2 : ℝ) ≤ Real.sqrt L := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2T : Real.log (2 / (δ / T)) ≤ 2 * L := by
    rw [show 2 / (δ / T) = 2 * (T / δ) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hterm : ∀ k : ℕ, alpha (k + 1) (δ / T) ≤ 2 * Real.sqrt L * (1 / Real.sqrt ((k : ℝ) + 1)) := by
    intro k
    unfold alpha
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsk : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk
    push_cast
    have h1 : Real.sqrt (Real.log (2 / (δ / T)) / (2 * ((k : ℝ) + 1))) ≤
        Real.sqrt L * (1 / Real.sqrt ((k : ℝ) + 1)) := by
      have : Real.log (2 / (δ / T)) / (2 * ((k : ℝ) + 1)) ≤ L / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hk]; nlinarith
      calc _ ≤ Real.sqrt (L / ((k : ℝ) + 1)) := Real.sqrt_le_sqrt this
        _ = _ := by rw [Real.sqrt_div hL0.le, div_eq_mul_one_div]
    have h2 : 1 / (2 * ((k : ℝ) + 1)) ≤ Real.sqrt L * (1 / Real.sqrt ((k : ℝ) + 1)) := by
      have hk2 : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
        have := Real.sqrt_le_sqrt (show (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq hk.le] at this
      calc 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / (2 * Real.sqrt ((k : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity); linarith
        _ = (1 / 2) * (1 / Real.sqrt ((k : ℝ) + 1)) := by field_simp
        _ ≤ Real.sqrt L * (1 / Real.sqrt ((k : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_right hsL (by positivity)
    linarith
  calc ∑ t : Fin T, alpha (t.val + 1) (δ / T)
      ≤ ∑ t : Fin T, 2 * Real.sqrt L * (1 / Real.sqrt ((t.val : ℝ) + 1)) :=
        Finset.sum_le_sum (fun t _ => hterm t.val)
    _ = 2 * Real.sqrt L * ∑ k ∈ Finset.range T, 1 / Real.sqrt ((k : ℝ) + 1) := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / Real.sqrt ((k : ℝ) + 1)) T
    _ ≤ 2 * Real.sqrt L * (2 * Real.sqrt T) := by
        gcongr; exact sum_inv_sqrt_le T
    _ = 4 * Real.sqrt (T * L) := by
        rw [Real.sqrt_mul hT0.le]; ring

lemma alpha_nonneg {t : ℕ} {β : ℝ} : 0 ≤ alpha t β := by
  unfold alpha; positivity

/-! ### The good event for Theorem 5 -/

lemma samplesGood_prefix {T : ℕ} {V : Fin T → ℝ} (hV : SamplesGood V) {t : ℕ} (htT : t ≤ T) :
    SamplesGood (prefixMap T t V) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [prefixMap_apply htT, prefixMap_apply htT] at hij
    have := hV.1 hij
    exact Fin.ext (by simpa using this)
  · rw [prefixMap_apply htT]; exact hV.2 _

lemma pi_prefix_dkwBad (μ : Measure ℝ) [IsProbabilityMeasure μ] {T t : ℕ} (htT : t ≤ T)
    (ht : 1 ≤ t) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Measure.pi (fun _ : Fin T => μ) (prefixMap T t ⁻¹' dkwBad μ t (dkwEps t β)) ≤
      ENNReal.ofReal β := by
  set P := Measure.pi (fun _ : Fin T => μ)
  set Pt := Measure.pi (fun _ : Fin t => μ)
  set A := dkwBad μ t (dkwEps t β)
  calc P (prefixMap T t ⁻¹' A) ≤ P (prefixMap T t ⁻¹' toMeasurable Pt A) :=
        measure_mono (preimage_mono (subset_toMeasurable Pt A))
    _ = (P.map (prefixMap T t)) (toMeasurable Pt A) :=
        (Measure.map_apply (measurable_prefixMap htT) (measurableSet_toMeasurable Pt A)).symm
    _ = Pt (toMeasurable Pt A) := by rw [map_prefixMap μ htT]
    _ = Pt A := measure_toMeasurable A
    _ ≤ ENNReal.ofReal β := pi_dkwBad_le μ ht hβ0 hβ1

/-- The bad event: some sample coincidence or boundary value, or a DKW failure for some prefix. -/
def badSet (μ : Measure ℝ) (T : ℕ) (δ : ℝ) : Set (Fin T → ℝ) :=
  {V | ¬ SamplesGood V} ∪
    ⋃ n : Fin T, prefixMap T (n.val + 1) ⁻¹' dkwBad μ (n.val + 1) (dkwEps (n.val + 1) (δ / T))

lemma pi_badSet_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (hac : μ ≪ volume) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Measure.pi (fun _ : Fin T => μ) (badSet μ T δ) ≤ ENNReal.ofReal δ := by
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hβ0 : 0 < δ / T := div_pos hδ0 (by linarith)
  have hβ1 : δ / T < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine (measure_union_le _ _).trans ?_
  rw [pi_not_samplesGood μ hμ hac T, zero_add]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ n : Fin T, Measure.pi (fun _ : Fin T => μ)
        (prefixMap T (n.val + 1) ⁻¹' dkwBad μ (n.val + 1) (dkwEps (n.val + 1) (δ / T)))
      ≤ ∑ _n : Fin T, ENNReal.ofReal (δ / T) :=
        Finset.sum_le_sum (fun n _ => pi_prefix_dkwBad μ (by omega) (by omega) hβ0 hβ1)
    _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
        congr 1; field_simp

lemma estCDF_round (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hT : 1 ≤ T) (hδ1 : δ < 1) {V : Fin T → ℝ} (hV : V ∉ badSet μ T δ) (n : Fin T) :
    EstCDF μ (alg2HatF T δ V n.val) (alpha (n.val + 1) (δ / T))
      (2 * alpha (n.val + 1) (δ / T)) := by
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hβ0 : 0 < δ / T := div_pos hδ0 (by linarith)
  have hβ1 : δ / T < 1 := by rw [div_lt_one (by linarith)]; linarith
  simp only [badSet, mem_union, mem_setOf_eq, mem_iUnion, mem_preimage, not_or, not_not,
    not_exists] at hV
  obtain ⟨hgood, hdkw⟩ := hV
  have hpg := samplesGood_prefix hgood (t := n.val + 1) (by omega)
  have hd := not_dkwBad (hdkw n)
  exact estCDF_hatF (by omega) (prefixMap T (n.val + 1) V) hpg
    (dkwEps_pos (by omega) hβ0 hβ1).le hd

end OLOBidRobust

open OLOBidRobust

theorem solution :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : ℕ) (ε : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : ℕ) (δ : ℝ)
      (ALG : OLOAlg K) (g : ℕ → ℕ → ℝ),
      1 ≤ K → 0 < ε → ε ≤ 1 / K → μ (Icc 0 1) = 1 → μ ≪ volume →
      2 ≤ T → 0 < δ → δ < 1 → HasRegretBound ALG T (g T K) →
      ∃ G : Set (Fin T → ℝ), MeasurableSet G ∧
        ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin T => μ) G ∧
        ∀ V ∈ G, ∀ hs : Fin T → Fin (K + 1),
          (⨆ s : {s : Strategy K // Measurable s}, ∑ t, uSb μ ε s.1 (hs t))
              - ∑ t, uSb μ ε (alg2Strat ε ALG δ V hs t) (hs t) ≤
            (⨆ q : QSet K, ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
                (q.1 j - alg2Q ε ALG δ V hs t j))
              + C * Real.sqrt (T * Real.log (T / δ)) ∧
          (⨆ q : QSet K, ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
                (q.1 j - alg2Q ε ALG δ V hs t j))
              + C * Real.sqrt (T * Real.log (T / δ)) ≤
            g T K + C * Real.sqrt (T * Real.log (T / δ)) ∧
          ∑ t, RevSb μ ε (alg2Strat ε ALG δ V hs t) (hs t) ≤
            Myer (cdf μ) * T + ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
                ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - alg2Q ε ALG δ V hs t j)
              + C * Real.sqrt (T * Real.log (T / δ)) ∧
          Myer (cdf μ) * T + ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
                ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - alg2Q ε ALG δ V hs t j)
              + C * Real.sqrt (T * Real.log (T / δ)) ≤
            Myer (cdf μ) * T + g T K + C * Real.sqrt (T * Real.log (T / δ)) := by
  refine ⟨40, by norm_num, ?_⟩
  intro K ε μ _ T δ ALG g hK hε hεK hμ hac hT hδ0 hδ1 hg
  set P := Measure.pi (fun _ : Fin T => μ)
  set B := badSet μ T δ
  have hB : P B ≤ ENNReal.ofReal δ := pi_badSet_le μ hμ hac (by omega) hδ0 hδ1
  refine ⟨(toMeasurable P B)ᶜ, (measurableSet_toMeasurable P B).compl,
    prob_compl_ge P B hδ0.le hB, fun V hV hs => ?_⟩
  have hVB : V ∉ B := fun h => hV (subset_toMeasurable P B h)
  -- per-round data
  set a : Fin T → ℝ := fun t => alpha (t.val + 1) (δ / T) with ha_def
  have ha0 : ∀ t, 0 ≤ a t := fun t => alpha_nonneg
  have hE : ∀ t : Fin T, EstCDF μ (alg2HatF T δ V t.val) (a t) (2 * a t) :=
    fun t => estCDF_round μ hδ0 (by omega) hδ1 hVB t
  set qt : Fin T → Fin (K + 1) → ℝ := fun t => alg2Q ε ALG δ V hs t with hqt_def
  have hqt : ∀ t, qt t ∈ QSet K := fun t => ALG.next_mem _
  have hstrat : ∀ t, alg2Strat ε ALG δ V hs t = sQ (alg2HatF T δ V t.val) (qt t) := fun _ => rfl
  have hgrad : ∀ t j, alg2Grad ε ALG δ V hs t j =
      gradQ (alg2HatF T δ V t.val) ε (qt t) (hs t) j := by
    intro t j
    simp only [alg2Grad, alg2Feedback, hsExt, dif_pos t.isLt]
    rfl
  -- the OLO regret bound
  have hreg : ∀ q ∈ QSet K,
      ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j * (q j - alg2Q ε ALG δ V hs t j) ≤ g T K := by
    intro q hq
    have hfb : ∀ t : Fin T, ∀ j, |alg2Feedback ε δ V hs t
        (oloPlay ALG (alg2Feedback ε δ V hs) t) j| ≤ 1 :=
      fun t j => gradQ_abs_le hε hεK _ _ _ j
    exact olo_regret ALG hg (alg2Feedback ε δ V hs) hfb q hq
  have hbdd : BddAbove (Set.range (fun q : QSet K => ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
      (q.1 j - alg2Q ε ALG δ V hs t j))) := ⟨g T K, by rintro _ ⟨q, rfl⟩; exact hreg q.1 q.2⟩
  have hq0 : (Pi.single 0 1 : Fin (K + 1) → ℝ) ∈ QSet K := by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases h : j = 0 <;> simp [h]
    · simp
  have hne : Nonempty (QSet K) := ⟨⟨_, hq0⟩⟩
  have hsum := sum_alpha_le hT hδ0 hδ1
  set R := Real.sqrt (T * Real.log (T / δ))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- regret
    have hneS : Nonempty {s : Strategy K // Measurable s} := ⟨⟨fun _ => 0, measurable_const⟩⟩
    rw [sub_le_iff_le_add]
    refine ciSup_le (fun s => ?_)
    set q' := qS μ s.1
    have hq' : q' ∈ QSet K := qS_mem μ s.1 s.2
    have hpt : ∀ t, uSb μ ε s.1 (hs t) ≤ uSb μ ε (alg2Strat ε ALG δ V hs t) (hs t) +
        ∑ j, alg2Grad ε ALG δ V hs t j * (q' j - alg2Q ε ALG δ V hs t j) + 10 * a t := by
      intro t
      have := round_util μ hμ hac (hE t) hε hεK (hqt t) s.1 s.2 (hs t)
      rw [hstrat]
      simp only [hgrad]
      linarith
    have hL : ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j * (q' j - alg2Q ε ALG δ V hs t j) ≤
        ⨆ q : QSet K, ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j * (q.1 j - alg2Q ε ALG δ V hs t j) :=
      le_ciSup hbdd ⟨q', hq'⟩
    calc ∑ t, uSb μ ε s.1 (hs t)
        ≤ ∑ t, (uSb μ ε (alg2Strat ε ALG δ V hs t) (hs t) +
            ∑ j, alg2Grad ε ALG δ V hs t j * (q' j - alg2Q ε ALG δ V hs t j) + 10 * a t) :=
          Finset.sum_le_sum (fun t _ => hpt t)
      _ = ∑ t, uSb μ ε (alg2Strat ε ALG δ V hs t) (hs t) +
            ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j * (q' j - alg2Q ε ALG δ V hs t j) +
            10 * ∑ t, a t := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by nlinarith
  · -- linearized regret ≤ g
    have : (⨆ q : QSet K, ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
        (q.1 j - alg2Q ε ALG δ V hs t j)) ≤ g T K := ciSup_le (fun q => hreg q.1 q.2)
    linarith
  · -- revenue
    have hpt : ∀ t, RevSb μ ε (alg2Strat ε ALG δ V hs t) (hs t) ≤ Myer (cdf μ) +
        ∑ j, alg2Grad ε ALG δ V hs t j *
          ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - alg2Q ε ALG δ V hs t j) + 10 * a t := by
      intro t
      have := round_rev μ hμ hac (hE t) hε hεK (hqt t) (hs t)
      rw [hstrat]
      simp only [hgrad]
      linarith [ha0 t]
    calc ∑ t, RevSb μ ε (alg2Strat ε ALG δ V hs t) (hs t)
        ≤ ∑ t, (Myer (cdf μ) + ∑ j, alg2Grad ε ALG δ V hs t j *
            ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - alg2Q ε ALG δ V hs t j) + 10 * a t) :=
          Finset.sum_le_sum (fun t _ => hpt t)
      _ = Myer (cdf μ) * T + ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
            ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - alg2Q ε ALG δ V hs t j) +
            10 * ∑ t, a t := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
          simp [mul_comm]
      _ ≤ _ := by nlinarith
  · have := hreg _ hq0
    linarith
