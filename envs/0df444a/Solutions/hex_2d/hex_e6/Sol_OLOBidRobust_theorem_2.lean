-- Prove2me | solution 1 for OLOBidRobust.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:59:13.576218+00:00
-- url     : https://prove2.me/submissions/858cf39a-347b-411d-89bd-12ca6ca8f671

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model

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

open OLOBidRobust

theorem solution (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / K)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (T : ℕ) (mu : (Fin T → Fin (K + 1)) → ℝ) (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1)))
    (A : Fin T → (Fin T → Fin (K + 1)) → Strategy K) (hA : ∀ t hs, IsMonoLC ε (A t hs)) :
    totalRev μ ε mu A ≤ Myer (cdf μ) * T + ∑ t, Eseq mu (fun hs =>
        ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (0 - pS μ (A t hs) k)) ∧
    Myer (cdf μ) * T + ∑ t, Eseq mu (fun hs =>
        ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (0 - pS μ (A t hs) k)) ≤
      Myer (cdf μ) * T + LRegret (cdf μ) ε mu (fun t hs => pS μ (A t hs)) := by
  obtain ⟨hmu0, hmu1⟩ := hmu
  constructor
  · unfold totalRev
    have hE : ∀ t : Fin T, Eseq mu (fun hs => RevSb μ ε (A t hs) (hs t)) ≤
        Myer (cdf μ) + Eseq mu (fun hs =>
          ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (0 - pS μ (A t hs) k)) := by
      intro t
      unfold Eseq
      calc ∑ hs, mu hs * RevSb μ ε (A t hs) (hs t)
          ≤ ∑ hs, mu hs * (Myer (cdf μ) +
              ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (0 - pS μ (A t hs) k)) :=
            Finset.sum_le_sum (fun hs _ => mul_le_mul_of_nonneg_left
              (round_bound μ hε (A t hs) (hA t hs).1 (hs t)) (hmu0 hs))
        _ = _ := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmu1, one_mul]
    calc ∑ t, Eseq mu (fun hs => RevSb μ ε (A t hs) (hs t))
        ≤ ∑ t : Fin T, (Myer (cdf μ) + Eseq mu (fun hs =>
          ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (0 - pS μ (A t hs) k))) :=
          Finset.sum_le_sum (fun t _ => hE t)
      _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]
  · gcongr
    unfold LRegret
    have h0 : (0 : Fin K → ℝ) ∈ PSet K := ⟨fun j => ⟨le_rfl, zero_le_one⟩, fun _ _ _ => le_rfl⟩
    refine le_trans (le_of_eq ?_) (le_ciSup (f := fun p : PSet K => ∑ t, Eseq mu (fun hs =>
      ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (p.1 k - pS μ (A t hs) k))) ?_ ⟨0, h0⟩)
    · rfl
    · refine ⟨∑ t : Fin T, (K : ℝ), ?_⟩
      rintro _ ⟨p, rfl⟩
      refine Finset.sum_le_sum (fun t _ => ?_)
      unfold Eseq
      calc ∑ hs, mu hs * ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (p.1 k - pS μ (A t hs) k)
          ≤ ∑ hs, mu hs * (K : ℝ) := by
            refine Finset.sum_le_sum (fun hs _ => mul_le_mul_of_nonneg_left ?_ (hmu0 hs))
            calc ∑ k, gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (p.1 k - pS μ (A t hs) k)
                ≤ ∑ k : Fin K, (1 : ℝ) := by
                  refine Finset.sum_le_sum (fun k _ => ?_)
                  have hg := gradP_abs_le hε hεK (cdf μ) (pS μ (A t hs)) (hs t) k
                  have hp := p.2.1 k
                  have hq := pS_mem μ (A t hs) k
                  have : |p.1 k - pS μ (A t hs) k| ≤ 1 := by
                    rw [abs_le]; constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
                  calc _ ≤ |gradP (cdf μ) ε (pS μ (A t hs)) (hs t) k * (p.1 k - pS μ (A t hs) k)| :=
                        le_abs_self _
                    _ = _ := abs_mul _ _
                    _ ≤ 1 * 1 := mul_le_mul hg this (abs_nonneg _) zero_le_one
                    _ = 1 := by ring
              _ = K := by simp
        _ = K := by rw [← Finset.sum_mul, hmu1, one_mul]
