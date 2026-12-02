-- Prove2me | solution 1 for SkipListConc.Supplement.theorem_D
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T06:02:22.49814+00:00
-- url     : https://prove2.me/submissions/fa13a3f8-c7a0-4399-9718-e5ba4f900235

import Mathlib
import Definitions.hex_5d.hex_d6.Def_SkipListConc_Supplement_IsTRule
import Definitions.hex_71.hex_b8.Def_SkipListConc_entropy
import Definitions.hex_f8.hex_ed.Def_SkipListConc_Supplement_ruleTotalCost

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.SD

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Partition of an event by the value of a finite vector of random variables. -/
lemma meas_vec_tsum (P : Measure Ω) (j : ℕ) (Y : Fin j → Ω → ℕ) (hY : ∀ i, Measurable (Y i))
    (E : Set Ω) (hE : MeasurableSet E) (S : Set (Fin j → ℕ)) :
    P (E ∩ {ω | (fun i => Y i ω) ∈ S}) =
      ∑' t : S, P (E ∩ {ω | (fun i => Y i ω) = (t : Fin j → ℕ)}) := by
  have hV : Measurable (fun ω i => Y i ω) := measurable_pi_lambda _ hY
  have hset : E ∩ {ω | (fun i => Y i ω) ∈ S} =
      ⋃ t : S, E ∩ {ω | (fun i => Y i ω) = (t : Fin j → ℕ)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨_, h2⟩, h1, rfl⟩
    · rintro ⟨t, h1, h2⟩; exact ⟨h1, h2 ▸ t.2⟩
  rw [hset]
  refine measure_iUnion ?_ ?_
  · intro a b hab
    refine Set.disjoint_left.mpr ?_
    intro ω ha hb
    exact hab (Subtype.ext (ha.2.symm.trans hb.2))
  · intro t
    exact hE.inter (hV (measurableSet_singleton (t : Fin j → ℕ)))

/-- A past `t` as an event of a process. -/
def pastEv (M : ℕ → Ω → ℕ) (j : ℕ) (t : Fin j → ℕ) : Set Ω :=
  {ω | ∀ i, 1 ≤ i → i ≤ j → M i ω = (if h : 1 ≤ i ∧ i ≤ j then t ⟨i - 1, by omega⟩ else 0)}

lemma pastEv_eq (M : ℕ → Ω → ℕ) (j : ℕ) (t : Fin j → ℕ) :
    pastEv M j t = {ω | (fun i : Fin j => M ((i : ℕ) + 1) ω) = t} := by
  ext ω
  simp only [pastEv, Set.mem_setOf_eq]
  constructor
  · intro h
    funext i
    have := h ((i : ℕ) + 1) (by omega) (by omega)
    rw [dif_pos (by omega)] at this
    simpa using this
  · intro h i h1 h2
    rw [dif_pos (by omega)]
    have := congrFun h ⟨i - 1, by omega⟩
    simp only at this
    have e : i - 1 + 1 = i := by omega
    rw [e] at this
    exact this


lemma morris_vec_set (M : ℕ → Ω → ℕ) (j : ℕ) (hj : 1 ≤ j) (c : ℕ) :
    {ω | M j ω = c} = {ω | (fun i : Fin j => M ((i : ℕ) + 1) ω) ∈
      {t : Fin j → ℕ | t ⟨j - 1, by omega⟩ = c}} := by
  ext ω
  simp only [Set.mem_setOf_eq]
  have e : j - 1 + 1 = j := by omega
  rw [e]

lemma morris_step {p : ℝ} {P : Measure Ω} {M : ℕ → Ω → ℕ} (hM : Supplement.IsMorrisChain p P M)
    (j : ℕ) (hj : 1 ≤ j) (c : ℕ) :
    P ({ω | M (j + 1) ω = c + 1} ∩ {ω | M j ω = c}) = ENNReal.ofReal (p ^ c) * P {ω | M j ω = c} ∧
    P ({ω | M (j + 1) ω = c} ∩ {ω | M j ω = c}) = ENNReal.ofReal (1 - p ^ c) * P {ω | M j ω = c} := by
  have hY : ∀ i : Fin j, Measurable (fun ω => M ((i : ℕ) + 1) ω) := fun i => hM.measurable _
  have hmain : ∀ d : ℕ, (∀ t : Fin j → ℕ, t ⟨j - 1, by omega⟩ = c →
      P ({ω | M (j + 1) ω = d} ∩ pastEv M j t) = ENNReal.ofReal (if d = c then 1 - p ^ c else p ^ c) *
        P (pastEv M j t)) → d = c ∨ d = c + 1 →
      P ({ω | M (j + 1) ω = d} ∩ {ω | M j ω = c}) =
        ENNReal.ofReal (if d = c then 1 - p ^ c else p ^ c) * P {ω | M j ω = c} := by
    intro d h _
    rw [morris_vec_set M j hj c]
    have hE : MeasurableSet {ω | M (j + 1) ω = d} := hM.measurable _ (measurableSet_singleton d)
    rw [meas_vec_tsum P j _ hY _ hE]
    have h2 := meas_vec_tsum P j _ hY Set.univ MeasurableSet.univ
      {t : Fin j → ℕ | t ⟨j - 1, by omega⟩ = c}
    simp only [Set.univ_inter] at h2
    rw [h2, ← ENNReal.tsum_mul_left]
    refine tsum_congr ?_
    intro t
    have := h t.1 t.2
    rw [pastEv_eq] at this
    exact this
  have hpast : ∀ t : Fin j → ℕ, t ⟨j - 1, by omega⟩ = c →
      P ({ω | M (j + 1) ω = c + 1} ∩ pastEv M j t) = ENNReal.ofReal (p ^ c) * P (pastEv M j t) ∧
      P ({ω | M (j + 1) ω = c} ∩ pastEv M j t) = ENNReal.ofReal (1 - p ^ c) * P (pastEv M j t) := by
    intro t ht
    have := hM.step j hj (fun i => if h : 1 ≤ i ∧ i ≤ j then t ⟨i - 1, by omega⟩ else 0)
    have hjj : (if h : 1 ≤ j ∧ j ≤ j then t ⟨j - 1, by omega⟩ else 0) = c := by
      rw [dif_pos (by omega)]; exact ht
    rw [hjj] at this
    constructor
    · have h1 := this.1
      rw [Set.inter_comm]
      exact h1
    · have h1 := this.2
      rw [Set.inter_comm]
      exact h1
  constructor
  · have := hmain (c + 1) (fun t ht => by simpa using (hpast t ht).1) (Or.inr rfl)
    simpa using this
  · have := hmain c (fun t ht => by simpa using (hpast t ht).2) (Or.inl rfl)
    simpa using this


lemma morris_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℕ} (hM : Supplement.IsMorrisChain p P M)
    (j : ℕ) (hj : 1 ≤ j) (c c' : ℕ) (h1 : c ≠ c') (h2 : c ≠ c' + 1) :
    P ({ω | M (j + 1) ω = c} ∩ {ω | M j ω = c'}) = 0 := by
  have hm : ∀ k, MeasurableSet {ω | M k ω = c} := fun k => hM.measurable _ (measurableSet_singleton _)
  have hm' : ∀ k d, MeasurableSet {ω | M k ω = d} := fun k d => hM.measurable _ (measurableSet_singleton _)
  obtain ⟨hs1, hs2⟩ := morris_step hM j hj c'
  set A := P {ω | M j ω = c'} with hA
  have hAfin : A ≠ ⊤ := measure_ne_top _ _
  have hsum : P ({ω | M (j + 1) ω = c'} ∩ {ω | M j ω = c'}) +
      P ({ω | M (j + 1) ω = c' + 1} ∩ {ω | M j ω = c'}) = A := by
    rw [hs1, hs2, ← add_mul, ← ENNReal.ofReal_add (by have := pow_le_one₀ hp0.le hp1.le (n := c'); linarith)
      (by positivity)]
    have : 1 - p ^ c' + p ^ c' = 1 := by ring
    rw [this]; simp
  have hdisj1 : Disjoint ({ω | M (j + 1) ω = c'} ∩ {ω | M j ω = c'})
      ({ω | M (j + 1) ω = c' + 1} ∩ {ω | M j ω = c'}) := by
    refine Set.disjoint_left.mpr ?_
    intro ω ha hb
    have := ha.1.symm.trans hb.1
    simp at this
  have hdisj2 : Disjoint (({ω | M (j + 1) ω = c'} ∩ {ω | M j ω = c'}) ∪
      ({ω | M (j + 1) ω = c' + 1} ∩ {ω | M j ω = c'}))
      ({ω | M (j + 1) ω = c} ∩ {ω | M j ω = c'}) := by
    refine Set.disjoint_left.mpr ?_
    intro ω ha hb
    rcases ha with ha | ha
    · exact h1 (hb.1.symm.trans ha.1)
    · exact h2 (hb.1.symm.trans ha.1)
  have hle : P ((({ω | M (j + 1) ω = c'} ∩ {ω | M j ω = c'}) ∪
      ({ω | M (j + 1) ω = c' + 1} ∩ {ω | M j ω = c'})) ∪
      ({ω | M (j + 1) ω = c} ∩ {ω | M j ω = c'})) ≤ A := by
    apply measure_mono
    intro ω hω
    rcases hω with (h | h) | h <;> exact h.2
  rw [measure_union hdisj2 ((hm' _ _).inter (hm' _ _)),
    measure_union hdisj1 ((hm' _ _).inter (hm' _ _)), hsum] at hle
  have : A + P ({ω | M (j + 1) ω = c} ∩ {ω | M j ω = c'}) ≤ A + 0 := by simpa using hle
  exact le_antisymm ((ENNReal.add_le_add_iff_left hAfin).mp this) (zero_le')

lemma morris_next {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℕ} (hM : Supplement.IsMorrisChain p P M)
    (j : ℕ) (hj : 1 ≤ j) (c : ℕ) :
    (P {ω | M (j + 1) ω = c}).toReal = (1 - p ^ c) * (P {ω | M j ω = c}).toReal +
      (if c = 0 then 0 else p ^ (c - 1) * (P {ω | M j ω = c - 1}).toReal) := by
  have hm' : ∀ k d, MeasurableSet {ω | M k ω = d} := fun k d => hM.measurable _ (measurableSet_singleton _)
  have hpart : P {ω | M (j + 1) ω = c} =
      ∑' c' : ℕ, P ({ω | M (j + 1) ω = c} ∩ {ω | M j ω = c'}) := by
    rw [← measure_iUnion]
    · congr 1
      ext ω
      simp
    · intro a b hab
      refine Set.disjoint_left.mpr ?_
      intro ω ha hb
      exact hab (ha.2.symm.trans hb.2)
    · intro c'; exact (hm' _ _).inter (hm' _ _)
  have hp1' : 0 ≤ 1 - p ^ c := sub_nonneg.mpr (pow_le_one₀ hp0.le hp1.le)
  rw [hpart]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [tsum_eq_sum (s := {0})]
    · simp only [Finset.sum_singleton, if_true]
      have := (morris_step hM j hj 0).2
      rw [this]; simp
    · intro c' hc'
      simp only [Finset.mem_singleton] at hc'
      exact morris_zero hp0 hp1 hM j hj 0 c' (Ne.symm hc') (by omega)
  · obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
    rw [tsum_eq_sum (s := {c0 + 1, c0})]
    · rw [Finset.sum_pair (by omega)]
      have h1 := (morris_step hM j hj (c0 + 1)).2
      have h2 := (morris_step hM j hj c0).1
      rw [h1, h2, ENNReal.toReal_add (by
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp1',
        ENNReal.toReal_ofReal (by positivity)]
      simp
    · intro c' hc'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
      exact morris_zero hp0 hp1 hM j hj (c0 + 1) c' (Ne.symm hc'.1) (by omega)


/-- The one-step transport of a test function supported below `ℓ`. -/
lemma morris_transport {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℕ} (hM : Supplement.IsMorrisChain p P M)
    (j : ℕ) (hj : 1 ≤ j) (ℓ : ℕ) (g : ℕ → ℝ) (hg : g ℓ = 0) :
    ∑ c ∈ Finset.range ℓ, g c * (P {ω | M (j + 1) ω = c}).toReal =
      ∑ c ∈ Finset.range ℓ, (P {ω | M j ω = c}).toReal * ((1 - p ^ c) * g c + p ^ c * g (c + 1)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  set q : ℕ → ℝ := fun c => (P {ω | M j ω = c}).toReal with hq
  have h1 : ∀ c, g c * (P {ω | M (j + 1) ω = c}).toReal =
      g c * ((1 - p ^ c) * q c) + (if c = 0 then 0 else g c * (p ^ (c - 1) * q (c - 1))) := by
    intro c
    rw [morris_next hp0 hp1 hM j hj c]
    split_ifs <;> simp [hq] <;> ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun c => if c = 0 then (0:ℝ) else g c * (p ^ (c - 1) * q (c - 1)))]
  simp only [if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, add_zero]
  rw [show ∑ c ∈ Finset.range (ℓ' + 1), q c * ((1 - p ^ c) * g c + p ^ c * g (c + 1)) =
      ∑ c ∈ Finset.range (ℓ' + 1), (g c * ((1 - p ^ c) * q c) + g (c + 1) * (p ^ c * q c)) from
      Finset.sum_congr rfl (fun c _ => by ring), Finset.sum_add_distrib,
      Finset.sum_range_succ (fun c => g (c + 1) * (p ^ c * q c)), hg]
  ring


lemma sum_Ico_phi (b : ℝ) (ℓ c : ℕ) (hc : c < ℓ) :
    ∑ r ∈ Finset.Ico c ℓ, b ^ r = b ^ c + ∑ r ∈ Finset.Ico (c + 1) ℓ, b ^ r :=
  Finset.sum_eq_sum_Ico_succ_bot hc _

lemma morris_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} (hM : Supplement.IsMorrisChain p P M) (ℓ : ℕ) (j : ℕ) (hj : 2 ≤ j) :
    ((j : ℝ) - 1) * (P {ω | M j ω < ℓ}).toReal ≤ ∑ r ∈ Finset.Ico 1 ℓ, (1 / p) ^ r := by
  set q : ℕ → ℕ → ℝ := fun i c => (P {ω | M i ω = c}).toReal with hq
  set φ : ℕ → ℝ := fun c => ∑ r ∈ Finset.Ico c ℓ, (1 / p) ^ r with hφ
  have hφ0 : ∀ c, 0 ≤ φ c := fun c => Finset.sum_nonneg (fun r _ => by positivity)
  have hφℓ : φ ℓ = 0 := by simp [hφ]
  set s : ℕ → ℝ := fun i => ∑ c ∈ Finset.range ℓ, q i c with hs
  set a : ℕ → ℝ := fun i => ∑ c ∈ Finset.range ℓ, φ c * q i c with ha
  have hsP : ∀ i, (P {ω | M i ω < ℓ}).toReal = s i := by
    intro i
    have : {ω | M i ω < ℓ} = ⋃ c ∈ Finset.range ℓ, {ω | M i ω = c} := by
      ext ω; simp
    rw [this, measure_biUnion_finset]
    · rw [ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]
    · intro x _ y _ hxy
      refine Set.disjoint_left.mpr ?_
      intro ω h1 h2
      exact hxy (h1.symm.trans h2)
    · intro c _; exact hM.measurable _ (measurableSet_singleton _)
  have hq0 : ∀ i c, 0 ≤ q i c := fun i c => ENNReal.toReal_nonneg
  -- monotonicity of s
  have hsmono : ∀ i, 1 ≤ i → s (i + 1) ≤ s i := by
    intro i hi
    have := morris_transport hp0 hp1 hM i hi ℓ (fun c => if c < ℓ then 1 else 0) (by simp)
    have h1 : s (i + 1) = ∑ c ∈ Finset.range ℓ, (fun c => if c < ℓ then (1:ℝ) else 0) c *
        (P {ω | M (i + 1) ω = c}).toReal := by
      simp only [hs, hq]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [if_pos (Finset.mem_range.mp hc), one_mul]
    rw [h1, this]
    apply Finset.sum_le_sum
    intro c hc
    have hc' := Finset.mem_range.mp hc
    simp only [if_pos hc']
    have hpc : p ^ c ≤ 1 := pow_le_one₀ hp0.le hp1.le
    have hpc0 : 0 ≤ p ^ c := by positivity
    have : (if c + 1 < ℓ then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have := mul_le_mul_of_nonneg_left this hpc0
    have h3 : q i c * ((1 - p ^ c) * 1 + p ^ c * (if c + 1 < ℓ then (1:ℝ) else 0)) ≤ q i c * 1 := by
      apply mul_le_mul_of_nonneg_left _ (hq0 i c)
      nlinarith
    simpa [hq] using h3
  -- potential
  have hdrop : ∀ i, 1 ≤ i → a (i + 1) = a i - s i := by
    intro i hi
    have := morris_transport hp0 hp1 hM i hi ℓ φ hφℓ
    have h1 : a (i + 1) = ∑ c ∈ Finset.range ℓ, φ c * (P {ω | M (i + 1) ω = c}).toReal := rfl
    rw [h1, this, hs, ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have hc' := Finset.mem_range.mp hc
    have e : φ c = (1 / p) ^ c + φ (c + 1) := sum_Ico_phi _ ℓ c hc'
    have hk : p ^ c * (1 / p) ^ c = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    have : (1 - p ^ c) * φ c + p ^ c * φ (c + 1) = φ c - 1 := by
      rw [e]; nlinarith [hk]
    show q i c * ((1 - p ^ c) * φ c + p ^ c * φ (c + 1)) = φ c * q i c - q i c
    rw [this]; ring
  have ha0 : ∀ i, 0 ≤ a i := fun i => Finset.sum_nonneg (fun c _ => mul_nonneg (hφ0 c) (hq0 i c))
  have ha1 : a 1 ≤ φ 1 := by
    have hq1 : ∀ c, c ≠ 1 → q 1 c = 0 := by
      intro c hc
      have : P {ω | M 1 ω = c} = 0 := by
        apply measure_mono_null (t := {ω | ¬ M 1 ω = 1})
        · intro ω hω h1; exact hc (hω.symm.trans h1)
        · exact ae_iff.mp hM.init
      simp [hq, this]
    have hq1' : q 1 1 ≤ 1 := by
      simp only [hq]
      have := prob_le_one (μ := P) (s := {ω | M 1 ω = 1})
      exact ENNReal.toReal_mono (by simp) this |>.trans (by simp)
    calc a 1 = ∑ c ∈ Finset.range ℓ, φ c * q 1 c := rfl
      _ ≤ ∑ c ∈ Finset.range ℓ, if c = 1 then φ 1 else 0 := by
        apply Finset.sum_le_sum
        intro c _
        by_cases h : c = 1
        · subst h; simp only [if_true]
          calc φ 1 * q 1 1 ≤ φ 1 * 1 := mul_le_mul_of_nonneg_left hq1' (hφ0 1)
            _ = φ 1 := mul_one _
        · rw [if_neg h, hq1 c h]; simp
      _ ≤ φ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_refl _
        · exact hφ0 1
  have htel : ∀ n, a (n + 1) + ∑ i ∈ Finset.Ico 1 (n + 1), s i = a 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc]
      have := hdrop (n + 1) (by omega)
      linarith
  have hsj : ∀ i, 1 ≤ i → ∀ k, s (i + k) ≤ s i := by
    intro i hi k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hsmono (i + k) (by omega)
      rw [← add_assoc]; linarith
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  have hsum : ((n + 2 : ℕ) - 1 : ℝ) * s (n + 2) ≤ ∑ i ∈ Finset.Ico 1 (n + 2), s i := by
    have : ∑ i ∈ Finset.Ico 1 (n + 2), s (n + 2) ≤ ∑ i ∈ Finset.Ico 1 (n + 2), s i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      have := hsj i hi'.1 (n + 2 - i)
      rwa [show i + (n + 2 - i) = n + 2 by omega] at this
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    have e : ((n + 2 - 1 : ℕ) : ℝ) = ((n + 2 : ℕ) - 1 : ℝ) := by
      push_cast; ring
    rw [← e]; exact this
  rw [hsP]
  have := htel (n + 1)
  have h2 := ha0 (n + 2)
  have h3 : ∑ i ∈ Finset.Ico 1 (n + 2), s i ≤ a 1 := by linarith
  exact hsum.trans (h3.trans ha1)


lemma morris_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} (hM : Supplement.IsMorrisChain p P M) (ℓ j : ℕ) (hj : 2 ≤ j)
    (h : 4 * (1 / p) ^ ℓ ≤ (1 / p - 1) * j) :
    (1 : ENNReal) / 2 ≤ P {ω | ℓ ≤ M j ω} := by
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have h1 := morris_lower hp0 hp1 hM ℓ j hj
  have hgeo : ∑ r ∈ Finset.Ico 1 ℓ, (1 / p) ^ r ≤ (1 / p) ^ ℓ / (1 / p - 1) := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · rw [Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty]
      exact div_nonneg (by positivity) (by linarith)
    have := geom_sum_Ico (x := 1 / p) hb.ne' (m := 1) (n := ℓ) (by omega)
    rw [this]
    have : (1 / p) ^ 1 > 0 := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hs : (P {ω | M j ω < ℓ}).toReal ≤ 1 / 2 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have h2 : ((j : ℝ) - 1) * (1 / 2) < ((j : ℝ) - 1) * (P {ω | M j ω < ℓ}).toReal :=
      mul_lt_mul_of_pos_left hcon (by linarith)
    have h3 : ∑ r ∈ Finset.Ico 1 ℓ, (1 / p) ^ r ≤ ((j : ℝ) - 1) / 2 := by
      refine hgeo.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hcompl : P {ω | ℓ ≤ M j ω} = 1 - P {ω | M j ω < ℓ} := by
    have : {ω | ℓ ≤ M j ω} = {ω | M j ω < ℓ}ᶜ := by ext ω; simp
    have hms : MeasurableSet {ω | M j ω < ℓ} := hM.measurable j measurableSet_Iio
    rw [this, prob_compl_eq_one_sub hms]
  rw [hcompl]
  have hfin : P {ω | M j ω < ℓ} ≠ ⊤ := measure_ne_top _ _
  have : P {ω | M j ω < ℓ} ≤ 1 / 2 := by
    rw [← ENNReal.ofReal_toReal hfin]
    calc ENNReal.ofReal (P {ω | M j ω < ℓ}).toReal ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hs
      _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h12 : (1 : ENNReal) - 1 / 2 = 1 / 2 := by
    rw [one_div, ENNReal.one_sub_inv_two]
  calc (1:ENNReal) / 2 = 1 - 1 / 2 := h12.symm
    _ ≤ 1 - P {ω | M j ω < ℓ} := tsub_le_tsub_left this _

lemma hazard {p : ℝ} {K : ℕ} {α : Type*} {P : Measure Ω} {H : α → ℕ → Ω → ℕ}
    (hH : Supplement.IsTRule p K P H) (y : α) (j : ℕ) (hj : 1 ≤ j) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ENNReal.ofReal p * P {ω | ℓ ≤ H y j ω} ≤ P {ω | ℓ + 1 ≤ H y j ω} := by
  set Y : ℕ → Ω → ℕ := fun i ω => min (H y i ω) ℓ with hYdef
  have hY : ∀ i : Fin j, Measurable (fun ω => Y ((i : ℕ) + 1) ω) :=
    fun i => (hH.measurable y _).min measurable_const
  set S : Set (Fin j → ℕ) := {t | t ⟨j - 1, by omega⟩ = ℓ} with hS
  have hset : {ω | ℓ ≤ H y j ω} = {ω | (fun i : Fin j => Y ((i : ℕ) + 1) ω) ∈ S} := by
    ext ω
    simp only [Set.mem_setOf_eq, hS, hYdef]
    have e : j - 1 + 1 = j := by omega
    rw [e]
    constructor
    · intro h; exact min_eq_right h
    · intro h; have := min_le_left (H y j ω) ℓ; omega
  have hE : MeasurableSet {ω | ℓ + 1 ≤ H y j ω} := (hH.measurable y j) measurableSet_Ici
  have hset2 : {ω | ℓ + 1 ≤ H y j ω} = {ω | ℓ + 1 ≤ H y j ω} ∩ {ω | (fun i : Fin j => Y ((i : ℕ) + 1) ω) ∈ S} := by
    rw [← hset]
    ext ω; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1
  have h1 := meas_vec_tsum P j _ hY Set.univ MeasurableSet.univ S
  simp only [Set.univ_inter] at h1
  have h2 := meas_vec_tsum P j _ hY _ hE S
  rw [hset, h1, hset2, h2, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun t => ?_)
  have := hH.T3 y ℓ j j hℓ hj le_rfl
    (fun i => if h : 1 ≤ i ∧ i ≤ j then t.1 ⟨i - 1, by omega⟩ else 0)
    (by rw [dif_pos (by omega)]; exact t.2)
  have ev : ∀ ω, (∀ i, 1 ≤ i → i ≤ j → min (H y i ω) ℓ =
        (if h : 1 ≤ i ∧ i ≤ j then t.1 ⟨i - 1, by omega⟩ else 0)) ↔
      (fun i : Fin j => Y ((i : ℕ) + 1) ω) = t.1 := by
    intro ω
    have := Set.ext_iff.mp (pastEv_eq Y j t.1) ω
    simpa [pastEv] using this
  have e1 : {ω | ∀ i, 1 ≤ i → i ≤ j → min (H y i ω) ℓ =
        (if h : 1 ≤ i ∧ i ≤ j then t.1 ⟨i - 1, by omega⟩ else 0)} =
      {ω | (fun i : Fin j => Y ((i : ℕ) + 1) ω) = t.1} := by ext ω; exact ev ω
  rw [e1] at this
  have e2 : {ω | (∀ i, 1 ≤ i → i ≤ j → min (H y i ω) ℓ =
        (if h : 1 ≤ i ∧ i ≤ j then t.1 ⟨i - 1, by omega⟩ else 0)) ∧ ℓ + 1 ≤ H y j ω} =
      {ω | ℓ + 1 ≤ H y j ω} ∩ {ω | (fun i : Fin j => Y ((i : ℕ) + 1) ω) = t.1} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    rw [ev ω, and_comm]
  rw [e2] at this
  exact this


lemma hazard_iter {p : ℝ} (hp0 : 0 < p) {K : ℕ} {α : Type*} {P : Measure Ω} {H : α → ℕ → Ω → ℕ}
    (hH : Supplement.IsTRule p K P H) (y : α) (j : ℕ) (hj : 1 ≤ j) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ v : ℕ, ENNReal.ofReal (p ^ v) * P {ω | ℓ ≤ H y j ω} ≤ P {ω | ℓ + v ≤ H y j ω} := by
  intro v
  induction v with
  | zero => simp
  | succ v ih =>
    have h := hazard hH y j hj (ℓ + v) (by omega)
    calc ENNReal.ofReal (p ^ (v + 1)) * P {ω | ℓ ≤ H y j ω}
        = ENNReal.ofReal p * (ENNReal.ofReal (p ^ v) * P {ω | ℓ ≤ H y j ω}) := by
          rw [pow_succ, ENNReal.ofReal_mul (by positivity), mul_assoc, mul_comm (ENNReal.ofReal p)]
          ring
      _ ≤ ENNReal.ofReal p * P {ω | ℓ + v ≤ H y j ω} := by gcongr
      _ ≤ P {ω | ℓ + v + 1 ≤ H y j ω} := h

lemma pow_ceil_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) (hj : 1 ≤ j) :
    (j : ℝ) ≤ (1 / p) ^ ⌈Real.logb (1 / p) j⌉₊ := by
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  calc (j : ℝ) = (1 / p) ^ (Real.logb (1 / p) j) := (Real.rpow_logb (by linarith) hb.ne' hjr).symm
    _ ≤ (1 / p) ^ ((⌈Real.logb (1 / p) j⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
    _ = _ := Real.rpow_natCast _ _

lemma pow_floor_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) (hj : 1 ≤ j) :
    (1 / p) ^ ⌊Real.logb (1 / p) j⌋₊ ≤ (j : ℝ) := by
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl : 0 ≤ Real.logb (1 / p) j := Real.logb_nonneg hb hj1
  calc (1 / p) ^ ⌊Real.logb (1 / p) j⌋₊ = (1 / p) ^ ((⌊Real.logb (1 / p) j⌋₊ : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ (1 / p) ^ (Real.logb (1 / p) j) := Real.rpow_le_rpow_of_exponent_le hb.le (Nat.floor_le hl)
    _ = j := Real.rpow_logb (by linarith) hb.ne' hjr

lemma upper_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α : Type*} {P : Measure Ω}
    {H : α → ℕ → Ω → ℕ} (hH : Supplement.IsTRule p K P H) (C1 : ℝ)
    (hC1 : ∀ y (j ℓ : ℕ), 1 ≤ j → 1 ≤ ℓ →
      P {ω | ℓ ≤ H y j ω} ≤ ENNReal.ofReal (C1 * j * p ^ ((ℓ : ℤ) - K)))
    (a1 : ℕ) (ha1 : |C1| * p ^ a1 ≤ 1 / 2) (hK : 1 ≤ K) (x : α) (j : ℕ) (hj : 1 ≤ j) :
    P {ω | K + ⌈Real.logb (1 / p) j⌉₊ + a1 ≤ H x j ω} ≤ 1 / 2 := by
  have h := hC1 x j (K + ⌈Real.logb (1 / p) j⌉₊ + a1) hj (by omega)
  refine h.trans ?_
  have e : ((K + ⌈Real.logb (1 / p) j⌉₊ + a1 : ℕ) : ℤ) - K = ((⌈Real.logb (1 / p) j⌉₊ + a1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, zpow_natCast]
  have hpj := pow_ceil_ge hp0 hp1 j hj
  have h1 : (j : ℝ) * p ^ ⌈Real.logb (1 / p) j⌉₊ ≤ 1 := by
    calc (j : ℝ) * p ^ ⌈Real.logb (1 / p) j⌉₊ ≤ (1 / p) ^ ⌈Real.logb (1 / p) j⌉₊ * p ^ ⌈Real.logb (1 / p) j⌉₊ :=
          mul_le_mul_of_nonneg_right hpj (by positivity)
      _ = 1 := by rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
  have h2 : C1 * j * p ^ (⌈Real.logb (1 / p) j⌉₊ + a1) ≤ 1 / 2 := by
    rw [pow_add]
    have : C1 * j * (p ^ ⌈Real.logb (1 / p) j⌉₊ * p ^ a1) =
        C1 * p ^ a1 * (j * p ^ ⌈Real.logb (1 / p) j⌉₊) := by ring
    rw [this]
    calc C1 * p ^ a1 * (j * p ^ ⌈Real.logb (1 / p) j⌉₊) ≤ |C1| * p ^ a1 * 1 := by
          apply mul_le_mul _ h1 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ 1 / 2 := by linarith
  calc ENNReal.ofReal (C1 * j * p ^ (⌈Real.logb (1 / p) j⌉₊ + a1)) ≤ ENNReal.ofReal (1 / 2) :=
        ENNReal.ofReal_le_ofReal h2
    _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma lower_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α : Type*} {P : Measure Ω}
    {H : α → ℕ → Ω → ℕ} (hH : Supplement.IsTRule p K P H) (A : ℕ)
    (hA : 4 / (1 / p - 1) ≤ (1 / p) ^ A) (y : α) (j : ℕ) (hj : 2 ≤ j) :
    (1 : ENNReal) / 2 ≤ P {ω | max 1 (⌊Real.logb (1 / p) j⌋₊ - A) ≤ H y j ω} := by
  haveI := hH.isProbabilityMeasure
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  by_cases hle : ⌊Real.logb (1 / p) j⌋₊ - A ≤ 1
  · have : {ω | max 1 (⌊Real.logb (1 / p) j⌋₊ - A) ≤ H y j ω} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rw [max_eq_left hle]; exact hH.one_le y j (by omega) ω
    rw [this, measure_univ]
    rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num)
  · push Not at hle
    obtain ⟨M, hM, hMH⟩ := hH.T2 y
    set ℓ := ⌊Real.logb (1 / p) j⌋₊ - A with hℓ
    have hfl := pow_floor_le hp0 hp1 j (by omega)
    have hpow : (1 / p) ^ ℓ * (1 / p) ^ A = (1 / p) ^ ⌊Real.logb (1 / p) j⌋₊ := by
      rw [← pow_add]; congr 1; omega
    have hbA : 4 ≤ (1 / p - 1) * (1 / p) ^ A := by
      have := mul_le_mul_of_nonneg_left hA (by linarith : (0:ℝ) ≤ 1 / p - 1)
      rwa [mul_div_cancel₀ _ (by linarith : (1 / p - 1) ≠ 0)] at this
    have h4 : 4 * (1 / p) ^ ℓ ≤ (1 / p - 1) * j := by
      have h0 : (0:ℝ) < (1 / p) ^ ℓ := by positivity
      calc 4 * (1 / p) ^ ℓ ≤ ((1 / p - 1) * (1 / p) ^ A) * (1 / p) ^ ℓ :=
            mul_le_mul_of_nonneg_right hbA h0.le
        _ = (1 / p - 1) * ((1 / p) ^ ℓ * (1 / p) ^ A) := by ring
        _ ≤ (1 / p - 1) * j := by
            rw [hpow]; exact mul_le_mul_of_nonneg_left hfl (by linarith)
    have := morris_half hp0 hp1 hM ℓ j hj h4
    refine this.trans (measure_mono ?_)
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have := hMH j (by omega) ω
    rw [max_eq_right (by omega)]
    omega

end SkipListConc.Dev.SD
end

section
namespace SkipListConc.Dev.SD

/-- The sequence of Theorem D. -/
def seqD {α : Type*} (l : List α) (y x : α) (m : ℕ) : List α :=
  l ++ l ++ List.replicate m y ++ List.replicate m x

lemma seqD_length {α : Type*} (l : List α) (y x : α) (m : ℕ) :
    (seqD l y x m).length = 2 * l.length + 2 * m := by
  simp [seqD]; ring

lemma seqD_toFinset {α : Type*} [DecidableEq α] (l : List α) (y x : α) (m : ℕ)
    (hy : y ∈ l) (hx : x ∈ l) : (seqD l y x m).toFinset = l.toFinset := by
  ext z
  simp only [seqD, List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_replicate]
  constructor
  · rintro (((h | h) | ⟨_, h⟩) | ⟨_, h⟩)
    · exact h
    · exact h
    · rw [h]; exact hy
    · rw [h]; exact hx
  · intro h; exact Or.inl (Or.inl (Or.inl h))

lemma seqD_count {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (y x : α) (m : ℕ)
    (hxy : x ≠ y) (z : α) (hz : z ∈ l) :
    (seqD l y x m).count z = 2 + (if z = y then m else 0) + (if z = x then m else 0) := by
  simp only [seqD, List.count_append, List.count_replicate]
  rw [List.count_eq_one_of_mem hl hz]
  have e1 : (y == z) = decide (z = y) := by
    by_cases h : z = y
    · subst h; simp
    · have : ¬ y = z := fun h' => h h'.symm
      simp [h, this]
  have e2 : (x == z) = decide (z = x) := by
    by_cases h : z = x
    · subst h; simp
    · have : ¬ x = z := fun h' => h h'.symm
      simp [h, this]
  rw [e1, e2]
  by_cases h1 : z = y <;> by_cases h2 : z = x <;> simp [h1, h2]

lemma seqD_take {α : Type*} (l : List α) (y x : α) (m t : ℕ) (h1 : 2 * l.length + m ≤ t)
    (h2 : t ≤ 2 * l.length + 2 * m) :
    (seqD l y x m).take t = (l ++ l ++ List.replicate m y) ++ List.replicate (t - (2 * l.length + m)) x := by
  unfold seqD
  rw [List.take_append, List.take_of_length_le (by simp; omega)]
  simp only [List.length_append, List.length_replicate]
  congr 1
  rw [List.take_replicate]
  congr 1; omega

lemma seqD_get {α : Type*} (l : List α) (y x : α) (m t : ℕ) (h1 : 2 * l.length + m ≤ t)
    (h2 : t < 2 * l.length + 2 * m) :
    (seqD l y x m)[t]? = some x := by
  unfold seqD
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_replicate]
  rw [List.getElem?_replicate]
  rw [if_pos (by omega)]

lemma search_ge {α : Type*} [LinearOrder α] (S : Finset α) (h : α → ℕ) (x y : α) (hy : y ∈ S)
    (U u : ℕ) (hx : h x < U) (hyh : U + u ≤ h y) : u ≤ SkipListConc.searchCost S h x := by
  unfold SkipListConc.searchCost
  have hsup : h y ≤ S.sup h := Finset.le_sup (f := h) hy
  calc u ≤ (Finset.Icc (h x) (S.sup h)).card := by
        rw [Nat.card_Icc]; omega
    _ = ∑ ℓ ∈ Finset.Icc (h x) (S.sup h), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun ℓ _ => by omega)


lemma cost_ge {α : Type*} [LinearOrder α] {Ω : Type*} (H : α → ℕ → Ω → ℕ) (ω : Ω) (l : List α)
    (hl : l.Nodup) (hn : 2 ≤ l.length) (y x : α) (hy : y ∈ l) (hx : x ∈ l) (hxy : x ≠ y) (m : ℕ)
    (U u : ℕ)
    (hmono : ∀ i j, 1 ≤ i → i ≤ j → H x i ω ≤ H x j ω)
    (hEx : H x (m + 2) ω < U) (hEy : U + u ≤ H y (m + 2) ω) :
    m * u ≤ Supplement.ruleTotalCost H (seqD l y x m) ω := by
  set σ := seqD l y x m with hσ
  set n := l.length with hn'
  have hlen : σ.length = 2 * n + 2 * m := seqD_length l y x m
  set G : ℕ → ℕ := fun t => if h : t < σ.length then
      SkipListConc.searchCost (SkipListConc.presentAt σ t)
        (fun z => if SkipListConc.opCount σ z t = 0 then 1 else H z (SkipListConc.opCount σ z t) ω)
        (σ.get ⟨t, h⟩) else 0 with hG
  have hsum : Supplement.ruleTotalCost H σ ω = ∑ t ∈ Finset.range σ.length, G t := by
    unfold Supplement.ruleTotalCost
    rw [← Fin.sum_univ_eq_sum_range G σ.length]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [hG, dif_pos t.2]
  rw [hsum]
  have hblock : ∀ t ∈ Finset.Ico (2 * n + m) (2 * n + 2 * m), u ≤ G t := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have hlt : t < σ.length := by omega
    have hg : σ[t]? = some x := seqD_get l y x m t ht.1 ht.2
    have hget : σ.get ⟨t, hlt⟩ = x := by
      obtain ⟨h, h2⟩ := List.getElem?_eq_some_iff.mp hg
      simpa using h2
    have htake := seqD_take l y x m t ht.1 ht.2.le
    have hcy : SkipListConc.opCount σ y t = m + 2 := by
      unfold SkipListConc.opCount
      rw [htake]
      simp only [List.count_append, List.count_replicate]
      rw [List.count_eq_one_of_mem hl hy]
      have : (x == y) = false := by simp [hxy]
      simp [this]; omega
    have hcx : SkipListConc.opCount σ x t = 2 + (t - (2 * n + m)) := by
      unfold SkipListConc.opCount
      rw [htake]
      simp only [List.count_append, List.count_replicate]
      rw [List.count_eq_one_of_mem hl hx]
      have : (y == x) = false := by simp [hxy.symm]
      simp [this]; omega
    have hyp : y ∈ SkipListConc.presentAt σ t := by
      unfold SkipListConc.presentAt
      rw [List.mem_toFinset]
      have hc : 0 < (σ.take t).count y := by
        have : SkipListConc.opCount σ y t = (σ.take t).count y := rfl
        omega
      exact (List.take_sublist_take_left (by omega : t ≤ t + 1)).subset (List.count_pos_iff.mp hc)
    simp only [hG, dif_pos hlt, hget]
    apply search_ge _ _ x y hyp U u
    · simp only [hcx]
      rw [if_neg (by omega)]
      exact lt_of_le_of_lt (hmono _ _ (by omega) (by omega)) hEx
    · simp only [hcy]
      rw [if_neg (by omega)]
      exact hEy
  calc m * u = ∑ t ∈ Finset.Ico (2 * n + m) (2 * n + 2 * m), u := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        congr 1; omega
    _ ≤ ∑ t ∈ Finset.Ico (2 * n + m) (2 * n + 2 * m), G t := Finset.sum_le_sum hblock
    _ ≤ ∑ t ∈ Finset.range σ.length, G t := by
        apply Finset.sum_le_sum_of_subset
        intro t ht
        rw [Finset.mem_Ico] at ht
        rw [Finset.mem_range]; omega


lemma nlog (n m : ℕ) (hnm : n ^ 2 ≤ m) (hm : 1 ≤ m) :
    (n : ℝ) * Real.log (2 * m) ≤ 3 * m := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnr : (n : ℝ) ^ 2 ≤ m := by exact_mod_cast hnm
  set t := Real.sqrt (2 * (m : ℝ)) with ht
  set s := Real.sqrt (m : ℝ) with hs
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hts : t ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hss : s ^ 2 = m := Real.sq_sqrt (by positivity)
  have hlog : Real.log (2 * m) ≤ 2 * t := by
    have h1 : Real.log (2 * m) = 2 * Real.log t := by
      rw [ht, Real.log_sqrt (by positivity)]; ring
    have h2 := Real.log_le_sub_one_of_pos ht0
    linarith
  have hns : (n : ℝ) ≤ s := by
    have := Real.abs_le_sqrt hnr
    rwa [abs_of_nonneg (by positivity)] at this
  have hts' : t ≤ 3 / 2 * s := by
    nlinarith [sq_nonneg (t - 3 / 2 * s), sq_nonneg (t + 3 / 2 * s)]
  calc (n : ℝ) * Real.log (2 * m) ≤ s * (2 * t) := by
        apply mul_le_mul hns hlog (by
          have : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
          exact this) hs0
    _ ≤ s * (2 * (3 / 2 * s)) := by gcongr
    _ = 3 * s ^ 2 := by ring
    _ = 3 * m := by rw [hss]


lemma entropy_seqD {α : Type*} [LinearOrder α] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (l : List α)
    (hl : l.Nodup) (n m : ℕ) (hn : l.length = n) (hn2 : 2 ≤ n) (hnm : n ^ 2 ≤ m)
    (y x : α) (hy : y ∈ l) (hx : x ∈ l) (hxy : x ≠ y) :
    SkipListConc.entropy p (seqD l y x m) ≤
      (1 + 9 / Real.log (1 / p)) * ((seqD l y x m).length : ℝ) := by
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have hlam : 0 < Real.log (1 / p) := Real.log_pos hb
  have hm4 : 4 ≤ m := by nlinarith
  have hmr : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnmr : (n : ℝ) ≤ m := by
    have : n ≤ m := by nlinarith
    exact_mod_cast this
  set σ := seqD l y x m with hσ
  have hlen : (σ.length : ℝ) = 2 * n + 2 * m := by
    rw [hσ, seqD_length, hn]; push_cast; ring
  set F : ℝ := (σ.length : ℝ) with hF
  set lam := Real.log (1 / p) with hlamdef
  have hlog4 : Real.logb (1 / p) 4 ≤ 3 / lam := by
    rw [Real.logb]
    apply div_le_div_of_nonneg_right _ hlam.le
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hlog4' : 0 ≤ Real.logb (1 / p) 4 := Real.logb_nonneg hb (by norm_num)
  have hlog2m : Real.logb (1 / p) (2 * m) = Real.log (2 * m) / lam := rfl
  have hlog2m0 : 0 ≤ Real.logb (1 / p) (2 * m) := Real.logb_nonneg hb (by linarith)
  have hFpos : 0 < F := by rw [hlen]; positivity
  set L4 := Real.logb (1 / p) 4 with hL4
  set L2 := Real.logb (1 / p) (2 * m) with hL2
  have hterm : ∀ z ∈ σ.toFinset, (σ.count z : ℝ) * Real.logb (1 / p) (F / (σ.count z : ℝ)) ≤
      (if z = y then ((m : ℝ) + 2) * L4 else 0) + (if z = x then ((m : ℝ) + 2) * L4 else 0) +
        2 * L2 := by
    intro z hz
    have hz' : z ∈ l := by
      rw [hσ, seqD_toFinset l y x m hy hx] at hz
      exact List.mem_toFinset.mp hz
    have hc := seqD_count l hl y x m hxy z hz'
    by_cases h1 : z = y
    · have h2 : ¬ z = x := fun h => hxy (h.symm.trans h1)
      rw [hc, if_pos h1, if_neg h2, if_pos h1, if_neg h2]
      have hcr : (((2 + m + 0 : ℕ)) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcr]
      have : Real.logb (1 / p) (F / ((m : ℝ) + 2)) ≤ L4 := by
        apply Real.logb_le_logb_of_le hb (div_pos hFpos (by positivity))
        rw [div_le_iff₀ (by positivity), hlen]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ (m : ℝ) + 2)]
    · by_cases h2 : z = x
      · rw [hc, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        have hcr : (((2 + 0 + m : ℕ)) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
        rw [hcr]
        have : Real.logb (1 / p) (F / ((m : ℝ) + 2)) ≤ L4 := by
          apply Real.logb_le_logb_of_le hb (div_pos hFpos (by positivity))
          rw [div_le_iff₀ (by positivity), hlen]; nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ (m : ℝ) + 2)]
      · rw [hc, if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        have hcr : (((2 + 0 + 0 : ℕ)) : ℝ) = 2 := by push_cast; ring
        rw [hcr]
        have : Real.logb (1 / p) (F / 2) ≤ L2 := by
          apply Real.logb_le_logb_of_le hb (div_pos hFpos (by positivity))
          rw [div_le_iff₀ (by positivity), hlen]; nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2)]
  unfold SkipListConc.entropy
  rw [← hF]
  have hsum := Finset.sum_le_sum hterm
  have hcard : (σ.toFinset.card : ℝ) = n := by
    rw [hσ, seqD_toFinset l y x m hy hx, List.toFinset_card_of_nodup hl, hn]
  have hy' : y ∈ σ.toFinset := by rw [hσ, seqD_toFinset l y x m hy hx]; exact List.mem_toFinset.mpr hy
  have hx' : x ∈ σ.toFinset := by rw [hσ, seqD_toFinset l y x m hy hx]; exact List.mem_toFinset.mpr hx
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' σ.toFinset y,
    Finset.sum_ite_eq' σ.toFinset x, if_pos hy', if_pos hx', Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hnl := nlog n m hnm (by omega)
  have e2 : (n : ℝ) * L2 = (n : ℝ) * Real.log (2 * m) / lam := by rw [hlog2m]; ring
  have hnL2 : (n : ℝ) * L2 ≤ 3 * m / lam := by
    rw [e2]; exact div_le_div_of_nonneg_right hnl hlam.le
  have h4 : ((m : ℝ) + 2) * L4 ≤ (m + 2) * (3 / lam) := mul_le_mul_of_nonneg_left hlog4 (by positivity)
  have hfin : F + (((m : ℝ) + 2) * L4 + ((m : ℝ) + 2) * L4 + n * (2 * L2)) ≤ (1 + 9 / lam) * F := by
    have h5 : ((m : ℝ) + 2) * (3 / lam) ≤ 6 * m / lam := by
      rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hlam.le; nlinarith
    have h6 : (n : ℝ) * (2 * L2) ≤ 6 * m / lam := by
      have : (n : ℝ) * (2 * L2) = 2 * ((n : ℝ) * L2) := by ring
      rw [this]
      have : 2 * (3 * (m : ℝ) / lam) = 6 * m / lam := by ring
      linarith
    have h7 : (6 * (m : ℝ) / lam) * 3 ≤ 9 / lam * F := by
      rw [hlen]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlam]
      nlinarith
    nlinarith
  linarith

end SkipListConc.Dev.SD
end

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Supplement

/-- Theorem D (lower bound for the confidence term) (Kapoor–Tanveer, *Counter-Free Self-Adjusting Skip Lists: Concentration Bounds*, STOC 2027
submission manuscript (sha256 f82c3d35…6dab6c), Theorem D, p.9). For every promotion
rule with properties (T1) to (T4) whose heights never decrease, there are constants
`c_{p,K}, C_{p,K} > 0` such that for every `n ≥ 2`, `m ≥ n²` and integer `u ≥ 1` there is a
sequence `σ_{n,m}` on `n` items with `F = 2m + 2n`, `Ent(σ_{n,m}) ≤ C_{p,K} F` and
`Pr[∑_t cost_t(x_t) ≥ c_{p,K} F u] ≥ c_{p,K} p^u`.

**Formalization Note** The rule is a height process `H` satisfying `IsTRule` on a linearly
ordered key type with infinitely many keys (so that sequences on `n` items exist for every `n`);
the constants are chosen after the rule, and `σ_{n,m}` before `u` (its name carries no `u`).
The cost of a search is the published `searchCost` with the heights of the rule
(`ruleTotalCost`). -/
theorem chk_theorem_D (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α : Type} [LinearOrder α] [Infinite α] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (H : α → ℕ → Ω → ℕ) (hH : IsTRule p K P H) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n m : ℕ, 2 ≤ n → n ^ 2 ≤ m →
        ∃ σ : List α, σ.toFinset.card = n ∧ σ.length = 2 * m + 2 * n ∧
          entropy p σ ≤ C * σ.length ∧
          ∀ u : ℕ, 1 ≤ u →
            ENNReal.ofReal (c * p ^ u) ≤
              P {ω | c * σ.length * u ≤ (ruleTotalCost H σ ω : ℝ)} := by
  haveI := hH.isProbabilityMeasure
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have hlam : 0 < Real.log (1 / p) := Real.log_pos hb
  obtain ⟨C1, hC1⟩ := hH.T1
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℕ, |C1| * p ^ a1 ≤ 1 / 2 := by
    obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * (|C1| + 1)) by positivity) hp1
    refine ⟨a, ?_⟩
    have h1 : (|C1| + 1) * p ^ a < 1 / 2 := by
      have := mul_lt_mul_of_pos_left ha (by positivity : (0:ℝ) < 2 * (|C1| + 1))
      have e : 2 * (|C1| + 1) * (1 / (2 * (|C1| + 1))) = 1 := by field_simp
      rw [e] at this
      nlinarith
    nlinarith [abs_nonneg C1, pow_pos hp0 a]
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (4 / (1 / p - 1)) hb
  have hA' : 4 / (1 / p - 1) ≤ (1 / p) ^ A := hA.le
  have hc0 : 0 < min (1 / 3 : ℝ) (p ^ (K + a1 + A + 1) / 4) := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / 3 : ℝ) (p ^ (K + a1 + A + 1) / 4), 1 + 9 / Real.log (1 / p), hc0,
    by positivity, ?_⟩
  intro n m hn hnm
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq α n
  set l := S.toList with hl
  have hlnd : l.Nodup := Finset.nodup_toList S
  have hlen : l.length = n := by rw [hl, Finset.length_toList, hS]
  set y := l[0]'(by omega) with hy
  set x := l[1]'(by omega) with hx
  have hyl : y ∈ l := List.getElem_mem _
  have hxl : x ∈ l := List.getElem_mem _
  have hxy : x ≠ y := by
    intro h
    have := (List.Nodup.getElem_inj_iff hlnd).mp h.symm
    omega
  refine ⟨Dev.SD.seqD l y x m, ?_, ?_, ?_, ?_⟩
  · rw [Dev.SD.seqD_toFinset l y x m hyl hxl, List.toFinset_card_of_nodup hlnd, hlen]
  · rw [Dev.SD.seqD_length, hlen]; ring
  · exact Dev.SD.entropy_seqD p hp0 hp1 l hlnd n m hlen hn hnm y x hyl hxl hxy
  intro u hu
  set j := m + 2 with hj
  set Ux := K + ⌈Real.logb (1 / p) (j : ℝ)⌉₊ + a1 with hUx
  set ℓ0 := max 1 (⌊Real.logb (1 / p) (j : ℝ)⌋₊ - A) with hℓ0
  set v := K + a1 + A + 1 + u with hv
  have hm4 : 4 ≤ m := by nlinarith
  -- the two events
  have hup := Dev.SD.upper_half hp0 hp1 hH C1 hC1 a1 ha1 hK x j (by omega)
  have hEx : (1 : ENNReal) / 2 ≤ P {ω | H x j ω < Ux} := by
    have hms : MeasurableSet {ω | Ux ≤ H x j ω} := hH.measurable x j measurableSet_Ici
    have : {ω | H x j ω < Ux} = {ω | Ux ≤ H x j ω}ᶜ := by ext ω; simp
    rw [this, prob_compl_eq_one_sub hms]
    have h12 : (1 : ENNReal) - 1 / 2 = 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
    calc (1:ENNReal) / 2 = 1 - 1 / 2 := h12.symm
      _ ≤ 1 - P {ω | Ux ≤ H x j ω} := tsub_le_tsub_left hup _
  have hly := Dev.SD.lower_half hp0 hp1 hH A hA' y j (by omega)
  have hhz := Dev.SD.hazard_iter hp0 hH y j (by omega) ℓ0 (by omega) v
  have hceil : ⌈Real.logb (1 / p) (j : ℝ)⌉₊ ≤ ⌊Real.logb (1 / p) (j : ℝ)⌋₊ + 1 :=
    Nat.ceil_le_floor_add_one _
  have hEy : ENNReal.ofReal (p ^ v) * (1 / 2) ≤ P {ω | Ux + u ≤ H y j ω} := by
    refine le_trans ?_ (le_trans hhz (measure_mono ?_))
    · exact mul_le_mul' le_rfl hly
    · intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      have : Ux + u ≤ ℓ0 + v := by
        have := le_max_right 1 (⌊Real.logb (1 / p) (j : ℝ)⌋₊ - A)
        rw [← hℓ0] at this
        rw [hUx, hv]; omega
      omega
  -- independence
  have hind := hH.T4.indepFun hxy
  have hprod : P ({ω | H x j ω < Ux} ∩ {ω | Ux + u ≤ H y j ω}) =
      P {ω | H x j ω < Ux} * P {ω | Ux + u ≤ H y j ω} := by
    have := hind.measure_inter_preimage_eq_mul {φ : ℕ → ℕ | φ j < Ux} {φ : ℕ → ℕ | Ux + u ≤ φ j}
      ((measurable_pi_apply j) measurableSet_Iio) ((measurable_pi_apply j) measurableSet_Ici)
    exact this
  have hPE : ENNReal.ofReal (min (1 / 3 : ℝ) (p ^ (K + a1 + A + 1) / 4) * p ^ u) ≤
      P ({ω | H x j ω < Ux} ∩ {ω | Ux + u ≤ H y j ω}) := by
    rw [hprod]
    have h1 : (1 / 2 : ENNReal) * (ENNReal.ofReal (p ^ v) * (1 / 2)) =
        ENNReal.ofReal (p ^ v / 4) := by
      have : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [this, ← ENNReal.ofReal_mul (pow_nonneg hp0.le v), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    calc ENNReal.ofReal (min (1 / 3 : ℝ) (p ^ (K + a1 + A + 1) / 4) * p ^ u)
        ≤ ENNReal.ofReal (p ^ v / 4) := by
          apply ENNReal.ofReal_le_ofReal
          have e : p ^ v = p ^ (K + a1 + A + 1) * p ^ u := by rw [hv]; exact pow_add p (K + a1 + A + 1) u
          rw [e]
          have := min_le_right (1 / 3 : ℝ) (p ^ (K + a1 + A + 1) / 4)
          have h0 : 0 < p ^ u := pow_pos hp0 u
          nlinarith
      _ = (1 / 2 : ENNReal) * (ENNReal.ofReal (p ^ v) * (1 / 2)) := h1.symm
      _ ≤ P {ω | H x j ω < Ux} * P {ω | Ux + u ≤ H y j ω} := mul_le_mul' hEx hEy
  refine le_trans hPE (measure_mono ?_)
  intro ω hω
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hω
  have hmono : ∀ i k, 1 ≤ i → i ≤ k → H x i ω ≤ H x k ω := by
    intro i k hi hik
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hH.mono x k (by omega) ω)
  have hcost := Dev.SD.cost_ge H ω l hlnd (by omega) y x hyl hxl hxy m Ux u hmono hω.1 hω.2
  simp only [Set.mem_setOf_eq]
  have hlenσ : ((Dev.SD.seqD l y x m).length : ℝ) = 2 * m + 2 * n := by
    rw [Dev.SD.seqD_length, hlen]; push_cast; ring
  have hcr : (m : ℝ) * u ≤ (ruleTotalCost H (Dev.SD.seqD l y x m) ω : ℝ) := by exact_mod_cast hcost
  have hnr : (2 * n : ℝ) ≤ m := by
    have : 2 * n ≤ m := by nlinarith
    exact_mod_cast this
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hcmin : min (1 / 3 : ℝ) (p ^ (K + a1 + A + 1) / 4) ≤ 1 / 3 := min_le_left _ _
  have hc0' : 0 ≤ min (1 / 3 : ℝ) (p ^ (K + a1 + A + 1) / 4) := hc0.le
  rw [hlenσ]
  have : min (1 / 3 : ℝ) (p ^ (K + a1 + A + 1) / 4) * (2 * m + 2 * n) ≤ m := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this hu0]

end SkipListConc.Supplement
end

theorem solution : type_of% @SkipListConc.Supplement.chk_theorem_D := @SkipListConc.Supplement.chk_theorem_D
