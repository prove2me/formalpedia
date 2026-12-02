-- Prove2me | solution 1 for SkipListConc.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:41:34.197956+00:00
-- url     : https://prove2.me/submissions/e5f21554-56b8-41ce-99bd-ac159cd30dab

import Mathlib
import Definitions.hex_b7.hex_fa.Def_SkipListConc_IsThick
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_e9.hex_00.Def_SkipListConc_incrementPMF
import Definitions.hex_5b.hex_93.Def_SkipListConc_heightPMF

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L34

open SkipListConc

/-- one update step -/
lemma geom_sum (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (q * (1 - q) ^ k) = 1 := by
  have hs : Summable (fun k : ℕ => q * (1 - q) ^ k) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by linarith) (by linarith)]
  have : q * (1 - (1 - q))⁻¹ = 1 := by rw [sub_sub_cancel]; exact mul_inv_cancel₀ hq0.ne'
  rw [this]; simp

lemma geom0_prob' (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : IsProbabilityMeasure (geom0 p) := by
  refine ⟨?_⟩
  unfold geom0
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have := geom_sum (1 - p) (by linarith) (by linarith)
  simp only [sub_sub_cancel] at this
  simpa using this

noncomputable def F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : ℕ :=
  if w.1 ≤ p ^ c then c + ((w.2.1 c : ℕ) + 1) + w.2.2 else c

lemma measF_slice (p : ℝ) (K : ℕ) (c : ℕ) : Measurable (F p (K := K) c) := by
  unfold F
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
  have h1 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => ((w.2.1 c : ℕ) + 1)) :=
    (measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
      ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd))
  exact (measurable_const.add h1).add (measurable_snd.comp measurable_snd)

lemma measF {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (K : ℕ) (A : Ω → ℕ)
    (W : Ω → ℝ × (ℕ → Fin K) × ℕ) (hA : Measurable A) (hW : Measurable W) :
    Measurable (fun ω => F p (A ω) (W ω)) := by
  have : Measurable (fun q : ℕ × (ℝ × (ℕ → Fin K) × ℕ) => F p q.1 q.2) :=
    measurable_from_prod_countable_right (fun c => measF_slice p K c)
  exact this.comp (hA.prodMk hW)

lemma height_succ (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (i : ℕ) (ω : Ω) :
    height p ξ x (i + 2) ω = F p (height p ξ x (i + 1) ω) (ξ (x, i + 2) ω) := by
  simp only [height, F]

lemma height_meas {Ω : Type*} [m : MeasurableSpace Ω] (p : ℝ) {K : ℕ} {α : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (i : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ i → Measurable (ξ (x, k))) : Measurable (height p ξ x i) := by
  induction i with
  | zero => exact measurable_const
  | succ n ih =>
    rcases n with _ | n
    · have h1 := h 1 le_rfl le_rfl
      have h2 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => (((w.2.1 0 : ℕ) + 1) + w.2.2)) :=
        ((measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).add
          (measurable_snd.comp measurable_snd)
      exact h2.comp h1
    · have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
      have h2 := h (n + 2) (by omega) le_rfl
      have := measF p K _ _ h1 h2
      have e : height p ξ x (n + 1 + 1) = fun ω => F p (height p ξ x (n + 1) ω) (ξ (x, n + 2) ω) := by
        funext ω; exact height_succ p ξ x n ω
      rw [e]; exact this

/-- independence of the past and the next draw -/
lemma indep_past {Ω : Type*} [mΩ : MeasurableSpace Ω] (p : ℝ) {K : ℕ} {α : Type*}
    (P : Measure Ω) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (x : α) (j : ℕ) :
    IndepFun (height p ξ x j) (ξ (x, j + 1)) P := by
  let m : α × ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (ξ i) inferInstance
  have hm : iIndep m P := hind
  have hle : ∀ i, m i ≤ mΩ := fun i => (hmeas i).comap_le
  let S : Set (α × ℕ) := {i | i.1 = x ∧ 1 ≤ i.2 ∧ i.2 ≤ j}
  let T : Set (α × ℕ) := {(x, j + 1)}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ h4
    simp only [T, Set.mem_singleton_iff, Prod.mk.injEq] at h4
    omega
  have hI := indep_iSup_of_disjoint hle hm hST
  have hT : (⨆ i ∈ T, m i) = m (x, j + 1) := by simp [T]
  rw [hT] at hI
  have hA : Measurable[⨆ i ∈ S, m i] (height p ξ x j) := by
    refine @height_meas Ω (⨆ i ∈ S, m i) p K α ξ x j ?_
    intro k hk1 hk2
    have hkS : (x, k) ∈ S := ⟨rfl, hk1, hk2⟩
    have : m (x, k) ≤ ⨆ i ∈ S, m i := le_iSup₂ (f := fun i (_ : i ∈ S) => m i) (x, k) hkS
    exact Measurable.mono (comap_measurable (ξ (x, k))) this le_rfl
  have h1 : MeasurableSpace.comap (height p ξ x j) inferInstance ≤ ⨆ i ∈ S, m i :=
    hA.comap_le
  exact indep_of_indep_of_le_left hI h1


lemma le_F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : c ≤ F p c w := by
  unfold F; split_ifs <;> omega

/-- gate law -/
lemma gate_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic (p ^ c)) = ENNReal.ofReal (p ^ c) := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have h0 : 0 ≤ p ^ c := by positivity
  have h1 : p ^ c ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have : Set.Iic (p ^ c) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (p ^ c) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
  rw [this, Real.volume_Icc]; simp

lemma gate_gt (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioi (p ^ c)) = ENNReal.ofReal (1 - p ^ c) := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  have h0 : 0 ≤ p ^ c := by positivity
  have h1 : p ^ c ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have : Set.Ioi (p ^ c) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (p ^ c) 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨a, _, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨a, by linarith, b⟩
  rw [this, Real.volume_Ioc]

lemma R_gt (p : ℝ) {K : ℕ} (ν : Measure (ℝ × (ℕ → Fin K) × ℕ)) (c l : ℕ) (h : l < c) :
    ν {w | F p c w = l} = 0 := by
  have : {w : ℝ × (ℕ → Fin K) × ℕ | F p c w = l} = ∅ := by
    ext w; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    have := le_F p c w; omega
  rw [this]; simp

lemma R_lt (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} (μJ : Measure (ℕ → Fin K))
    [IsProbabilityMeasure μJ] (c l : ℕ) (h : c < l) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (μJ.prod (geom0 p))) {w | F p c w = l} =
      ENNReal.ofReal (p ^ c) * (μJ.prod (geom0 p)) {q | ((q.1 c : ℕ) + 1) + q.2 = l - c} := by
  have : {w : ℝ × (ℕ → Fin K) × ℕ | F p c w = l} =
      Set.Iic (p ^ c) ×ˢ {q : (ℕ → Fin K) × ℕ | ((q.1 c : ℕ) + 1) + q.2 = l - c} := by
    ext w
    simp only [F, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Iic]
    split_ifs with h1
    · simp only [h1, true_and]; omega
    · simp only [h1, false_and, iff_false]; omega
  rw [this, Measure.prod_prod, gate_le p hp0 hp1]

lemma R_self (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} (μJ : Measure (ℕ → Fin K))
    [IsProbabilityMeasure μJ] (l : ℕ) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (μJ.prod (geom0 p))) {w | F p l w = l} =
      ENNReal.ofReal (1 - p ^ l) := by
  have hg := geom0_prob' p hp0 hp1
  have : {w : ℝ × (ℕ → Fin K) × ℕ | F p l w = l} = Set.Ioi (p ^ l) ×ˢ Set.univ := by
    ext w
    simp only [F, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
    split_ifs with h1
    · constructor
      · intro h; omega
      · intro h; exact absurd h (not_lt.2 h1)
    · exact ⟨fun _ => not_le.1 h1, fun _ => rfl⟩
  rw [this, Measure.prod_prod, gate_gt p hp0 hp1]
  simp


lemma formula (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hξ : IsPromotionNoise p K μJ P ξ) (x : α) (i l : ℕ) :
    (P {ω | height p ξ x (i + 2) ω = l}).toReal =
      ∑' c : ℕ, (P {ω | height p ξ x (i + 1) ω = c}).toReal *
        (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (μJ.prod (geom0 p)))
          {w | F p c w = l}).toReal := by
  have hP := hξ.isProbabilityMeasure
  have hμ := hξ.isProbabilityMeasure_jump
  have hg := geom0_prob' p hp0 hp1
  have hU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hA : Measurable (height p ξ x (i + 1)) :=
    height_meas p ξ x (i + 1) (fun k _ _ => hξ.measurable _)
  have hW : Measurable (ξ (x, i + 2)) := hξ.measurable _
  have hind : IndepFun (height p ξ x (i + 1)) (ξ (x, i + 2)) P :=
    indep_past p P ξ hξ.measurable hξ.indep x (i + 1)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hW.aemeasurable).1 hind
  have hF : Measurable (fun q : ℕ × (ℝ × (ℕ → Fin K) × ℕ) => F p q.1 q.2) :=
    measurable_from_prod_countable_right (fun c => measF_slice p K c)
  have hS : MeasurableSet {q : ℕ × (ℝ × (ℕ → Fin K) × ℕ) | F p q.1 q.2 = l} :=
    hF (measurableSet_singleton l)
  have e : {ω | height p ξ x (i + 2) ω = l} =
      (fun ω => (height p ξ x (i + 1) ω, ξ (x, i + 2) ω)) ⁻¹'
        {q : ℕ × (ℝ × (ℕ → Fin K) × ℕ) | F p q.1 q.2 = l} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage]; rw [height_succ]
  have hENN : P {ω | height p ξ x (i + 2) ω = l} =
      ∑' c : ℕ, (P {ω | height p ξ x (i + 1) ω = c}) *
        (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (μJ.prod (geom0 p)))
          {w | F p c w = l}) := by
    rw [e, ← Measure.map_apply (hA.prodMk hW) hS, hmap, Measure.prod_apply hS,
      lintegral_countable']
    refine tsum_congr (fun c => ?_)
    rw [mul_comm, hξ.law (x, i + 2), Measure.map_apply hA (measurableSet_singleton c)]
    rfl
  rw [hENN, ENNReal.tsum_toReal_eq]
  · refine tsum_congr (fun c => ?_)
    rw [ENNReal.toReal_mul]
  · intro c
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)


lemma main (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (x : α)
    (i : ℕ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hμ : IsThick β (heightPMF P p ξ x (i + 1)))
    (hΔ : ∀ c : ℕ, 1 ≤ c → IsThick β (incrementPMF p μJ c)) :
    IsThick β (heightPMF P p ξ x (i + 1 + 1)) := by
  have hP := hξ.isProbabilityMeasure
  have hμJ := hξ.isProbabilityMeasure_jump
  have hg := geom0_prob' p hp0 hp1
  have hU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  set M : ℕ → ℝ := heightPMF P p ξ x (i + 1) with hM
  set R : ℕ → ℕ → ℝ := fun c l => (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (μJ.prod (geom0 p)))
          {w | F p c w = l}).toReal with hR
  set ν : ℕ → ℝ := heightPMF P p ξ x (i + 1 + 1) with hν
  obtain ⟨_, _, hMnn, hM0, _, hMth⟩ := hμ
  have hRnn : ∀ c l, 0 ≤ R c l := fun c l => ENNReal.toReal_nonneg
  have hRgt : ∀ c l, l < c → R c l = 0 := by
    intro c l h; simp only [hR]; rw [R_gt p _ c l h]; simp
  have hRlt : ∀ c l, c < l → R c l = p ^ c * incrementPMF p μJ c (l - c) := by
    intro c l h
    simp only [hR]; rw [R_lt p hp0 hp1 μJ c l h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hRself : ∀ l, R l l = 1 - p ^ l := by
    intro l
    simp only [hR]; rw [R_self p hp0 hp1 μJ l, ENNReal.toReal_ofReal]
    have : p ^ l ≤ 1 := pow_le_one₀ hp0.le hp1.le
    linarith
  have hνform : ∀ l, ν l = ∑ c ∈ Finset.range (l + 1), M c * R c l := by
    intro l
    have h1 : ν l = ∑' c, M c * R c l := formula p hp0 hp1 P μJ ξ hξ x i l
    rw [h1]
    apply tsum_eq_sum
    intro c hc
    have : l < c := by simpa using hc
    rw [hRgt c l this]; simp
  refine ⟨hβ0, hβ1, fun l => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · rw [hνform 0]; simp [hM0]
  · have hmeasH : Measurable (height p ξ x (i + 1 + 1)) :=
      height_meas p ξ x (i + 1 + 1) (fun k _ _ => hξ.measurable _)
    have hmeas : ∀ r : ℕ, MeasurableSet {ω | height p ξ x (i + 1 + 1) ω = r} :=
      fun r => hmeasH (measurableSet_singleton r)
    have hdisj : Pairwise (Function.onFun Disjoint
        fun r : ℕ => {ω | height p ξ x (i + 1 + 1) ω = r}) := by
      intro a b hab
      rw [Function.onFun, Set.disjoint_left]
      intro q h1 h2
      exact hab (h1.symm.trans h2)
    have hU : (⋃ r : ℕ, {ω | height p ξ x (i + 1 + 1) ω = r}) = Set.univ := by
      ext q; simp
    have h1 := measure_iUnion hdisj hmeas (μ := P)
    rw [hU, measure_univ] at h1
    have hfin : ∀ r, P {ω | height p ξ x (i + 1 + 1) ω = r} ≠ ⊤ := fun r => measure_ne_top _ _
    have hs : Summable (fun r => (P {ω | height p ξ x (i + 1 + 1) ω = r}).toReal) :=
      ENNReal.summable_toReal (by rw [← h1]; exact ENNReal.one_ne_top)
    have := hs.hasSum
    rw [← ENNReal.tsum_toReal_eq hfin, ← h1] at this
    have e : ν = fun r => (P {ω | height p ξ x (i + 1 + 1) ω = r}).toReal := rfl
    rw [e]; simpa using this
  · intro l hl
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    have hn : 1 ≤ n := by omega
    simp only [Nat.add_sub_cancel]
    rw [hνform n, hνform (n + 1), Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n,
      Finset.sum_range_succ _ n, mul_add, Finset.mul_sum]
    have hterm : ∀ c ∈ Finset.range n, β * (M c * R c n) ≤ M c * R c (n + 1) := by
      intro c hc
      have hc' : c < n := by simpa using hc
      rcases Nat.eq_zero_or_pos c with rfl | hc1
      · simp [hM0]
      · have hth := (hΔ c hc1).2.2.2.2.2 (n + 1 - c) (by omega)
        have e : n + 1 - c - 1 = n - c := by omega
        rw [e] at hth
        rw [hRlt c n hc', hRlt c (n + 1) (by omega)]
        have e2 : n + 1 - c = n - c + 1 := by omega
        have hpc : 0 ≤ p ^ c := by positivity
        have := mul_le_mul_of_nonneg_left hth hpc
        have hm := hMnn c
        nlinarith [mul_le_mul_of_nonneg_left this hm]
    have hsumle := Finset.sum_le_sum hterm
    have hlast : β * (M n * R n n) ≤ M (n + 1) * R (n + 1) (n + 1) := by
      rw [hRself, hRself]
      have h1 := hMth (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      have hpn : p ^ (n + 1) ≤ p ^ n := pow_le_pow_of_le_one hp0.le hp1.le (by omega)
      have hpn1 : p ^ (n + 1) ≤ 1 := pow_le_one₀ hp0.le hp1.le
      have h2 : 0 ≤ 1 - p ^ (n + 1) := by linarith
      have h3 : 0 ≤ M n := hMnn n
      have hpn0 : p ^ n ≤ 1 := pow_le_one₀ hp0.le hp1.le
      nlinarith [mul_le_mul h1 (show 1 - p ^ n ≤ 1 - p ^ (n + 1) by linarith) (by linarith)
        (hMnn _), mul_nonneg h3 h2]
    have hextra : 0 ≤ M n * R n (n + 1) := mul_nonneg (hMnn n) (hRnn _ _)
    linarith

end SkipListConc.Dev.L34

namespace SkipListConc

theorem chk_lemma_3_4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hξ : IsPromotionNoise p K μJ P ξ) (x : α)
    (j : ℕ) (hj : 1 ≤ j) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hμ : IsThick β (heightPMF P p ξ x j))
    (hΔ : ∀ c : ℕ, 1 ≤ c → IsThick β (incrementPMF p μJ c)) :
    IsThick β (heightPMF P p ξ x (j + 1)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact Dev.L34.main p hp0 hp1 K P μJ ξ hξ x i β hβ0 hβ1 hμ hΔ

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_3_4 := @SkipListConc.chk_lemma_3_4
