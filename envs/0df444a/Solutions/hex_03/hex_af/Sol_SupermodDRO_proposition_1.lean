-- Prove2me | solution 1 for SupermodDRO.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-19T16:43:47.553387+00:00
-- url     : https://prove2.me/submissions/23a52934-b897-4a6c-8c94-50de5c835da4

import Mathlib
import Definitions.hex_0a.hex_fd.Def_DupacovaWets_Consistency_expect
import Definitions.hex_32.hex_81.Def_SupermodDRO_secondStageCost
import Definitions.hex_0c.hex_cf.Def_SupermodDRO_scenarioSet
import Definitions.hex_1e.hex_45.Def_SupermodDRO_scenarioWorstCase
import Definitions.hex_af.hex_24.Def_SupermodDRO_ScenarioAssumptions
import Definitions.hex_6c.hex_9c.Def_SupermodDRO_levelMass
import Theorems.hex_e8.hex_bb.Thm_SupermodDRO_g_convex_in_z
import Theorems.hex_d2.hex_2a.Thm_SupermodDRO_max_mad

open MeasureTheory SupermodDRO
open scoped BigOperators ENNReal

namespace SupermodDROProp1

/-! ### Part 1: Properties of `ScenarioAssumptions` and `levelMass` -/

private lemma strict_of_lt {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) {i : Fin n} (hlt : zl i < zu i) :
    zl i < μ i ∧ μ i < zu i ∧ 0 < δ i := by
  have h1 : zl i ≤ μ i := hsc.ordered.1 i
  have h2 : μ i ≤ zu i := hsc.ordered.2 i
  have h3 : 0 ≤ δ i := hsc.delta_nonneg i
  have hne_l : μ i ≠ zl i := by
    intro heq
    have := (hsc.wlog_mean i (Or.inr heq)).1
    linarith
  have hne_u : μ i ≠ zu i := by
    intro heq
    have := (hsc.wlog_mean i (Or.inl heq)).1
    linarith
  have hne_d : δ i ≠ 0 := by
    intro heq
    have := hsc.wlog_delta i heq
    linarith
  exact ⟨lt_of_le_of_ne h1 hne_l.symm, lt_of_le_of_ne h2 hne_u, lt_of_le_of_ne h3 hne_d.symm⟩

private lemma eq_of_not_lt {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) {i : Fin n} (h : ¬ zl i < zu i) :
    zl i = μ i ∧ μ i = zu i := by
  have h1 : zl i ≤ μ i := hsc.ordered.1 i
  have h2 : μ i ≤ zu i := hsc.ordered.2 i
  have hle : zu i ≤ zl i := le_of_not_gt h
  exact ⟨by linarith, by linarith⟩

private lemma deltaHat_bounds {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) {i : Fin n} (hlt : zl i < zu i) :
    0 < deltaHat (μ i) (δ i) (zl i) (zu i) ∧
      deltaHat (μ i) (δ i) (zl i) (zu i) ≤ δ i ∧
      deltaHat (μ i) (δ i) (zl i) (zu i) ≤
        2 * (zu i - μ i) * (μ i - zl i) / (zu i - zl i) := by
  obtain ⟨hl, hu, hd⟩ := strict_of_lt hsc hlt
  unfold deltaHat
  refine ⟨lt_min hd (by positivity), min_le_left _ _, min_le_right _ _⟩

private lemma levelMass_nonneg {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) (j : Fin 3) :
    0 ≤ levelMass (μ i) (δ i) (zl i) (zu i) j := by
  unfold levelMass
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    obtain ⟨hd_pos, _, hd_ub⟩ := deltaHat_bounds hsc hlt
    fin_cases j
    · dsimp; positivity
    · dsimp
      have hden : 0 < 2 * (zu i - μ i) * (μ i - zl i) := by positivity
      have hmul : deltaHat (μ i) (δ i) (zl i) (zu i) * (zu i - zl i) ≤
          2 * (zu i - μ i) * (μ i - zl i) := by
        have hpos : 0 < zu i - zl i := by linarith
        exact (le_div_iff₀ hpos).mp hd_ub
      have hdiv : deltaHat (μ i) (δ i) (zl i) (zu i) * (zu i - zl i) /
          (2 * (zu i - μ i) * (μ i - zl i)) ≤ 1 := (div_le_one hden).mpr hmul
      linarith
    · dsimp; positivity
  · fin_cases j <;> norm_num

private lemma vec3_eval {α : Type*} (a b c : α) :
    ![a, b, c] 0 = a ∧ ![a, b, c] 1 = b ∧ ![a, b, c] 2 = c := ⟨rfl, rfl, rfl⟩

private lemma levelMass_sum {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) :
    ∑ j : Fin 3, levelMass (μ i) (δ i) (zl i) (zu i) j = 1 := by
  rw [Fin.sum_univ_three]
  unfold levelMass
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    dsimp
    have h1 : μ i - zl i ≠ 0 := by linarith
    have h2 : zu i - μ i ≠ 0 := by linarith
    field_simp
    ring
  · have hv := vec3_eval (1 : ℝ) 0 0
    rw [hv.1, hv.2.1, hv.2.2]
    norm_num

private lemma levelMass_mean {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) :
    ∑ j : Fin 3, levelMass (μ i) (δ i) (zl i) (zu i) j *
      levelValue (μ i) (zl i) (zu i) j = μ i := by
  rw [Fin.sum_univ_three]
  unfold levelMass levelValue
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    dsimp
    have h1 : μ i - zl i ≠ 0 := by linarith
    have h2 : zu i - μ i ≠ 0 := by linarith
    field_simp
    ring
  · obtain ⟨h1, _⟩ := eq_of_not_lt hsc hlt
    have hv0 := vec3_eval (1 : ℝ) 0 0
    have hv1 := vec3_eval (zl i) (μ i) (zu i)
    rw [hv0.1, hv0.2.1, hv0.2.2, hv1.1, hv1.2.1, hv1.2.2]
    linarith

private lemma levelMass_mad {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) :
    ∑ j : Fin 3, levelMass (μ i) (δ i) (zl i) (zu i) j *
      |levelValue (μ i) (zl i) (zu i) j - μ i| ≤ δ i := by
  rw [Fin.sum_univ_three]
  unfold levelMass levelValue
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    obtain ⟨_, hd_le, _⟩ := deltaHat_bounds hsc hlt
    dsimp
    have h1 : |zl i - μ i| = μ i - zl i := by
      rw [abs_of_neg (by linarith)]; ring
    have h2 : |zu i - μ i| = zu i - μ i := abs_of_pos (by linarith)
    rw [h1, h2, sub_self, abs_zero, mul_zero, add_zero]
    have hne1 : μ i - zl i ≠ 0 := by linarith
    have hne2 : zu i - μ i ≠ 0 := by linarith
    have hcalc : deltaHat (μ i) (δ i) (zl i) (zu i) / (2 * (μ i - zl i)) * (μ i - zl i) +
        deltaHat (μ i) (δ i) (zl i) (zu i) / (2 * (zu i - μ i)) * (zu i - μ i) =
        deltaHat (μ i) (δ i) (zl i) (zu i) := by
      field_simp; ring
    linarith
  · obtain ⟨h1, _⟩ := eq_of_not_lt hsc hlt
    have hv0 := vec3_eval (1 : ℝ) 0 0
    have hv1 := vec3_eval (zl i) (μ i) (zu i)
    rw [hv0.1, hv0.2.1, hv0.2.2, hv1.1, hv1.2.1, hv1.2.2, h1, sub_self, abs_zero]
    have hd : 0 ≤ δ i := hsc.delta_nonneg i
    linarith

/-! ### Part 2: `EReal` arithmetic, convexity, and finite-grid expectations -/

private lemma ereal_coe_toENNReal (r : ℝ) : (r : EReal).toENNReal = ENNReal.ofReal r := by
  by_cases h : 0 ≤ r
  · lift r to NNReal using h
    simp
  · have hlt : r < 0 := lt_of_not_ge h
    rw [ENNReal.ofReal_of_nonpos (le_of_lt hlt)]
    exact EReal.toENNReal_of_nonpos (EReal.coe_nonpos.mpr (le_of_lt hlt))

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_mul_ne_bot_of_nonneg {a : ℝ} (ha : 0 ≤ a) {x : EReal} (hx : x ≠ ⊥) :
    (a : EReal) * x ≠ ⊥ := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · induction x using EReal.rec with
    | bot => exact False.elim (hx rfl)
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hpos)]
      exact top_ne_bot
    | coe r =>
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _

private lemma ereal_add_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x + y ≠ ⊥ := by
  induction x using EReal.rec with
  | bot => exact False.elim (hx rfl)
  | top => rw [EReal.top_add_of_ne_bot hy]; exact top_ne_bot
  | coe r =>
    induction y using EReal.rec with
    | bot => exact False.elim (hy rfl)
    | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)]; exact top_ne_bot
    | coe s => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma ereal_mul_add_of_nonneg {a : ℝ} (ha : 0 ≤ a) {x y : EReal}
    (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (a : EReal) * (x + y) = (a : EReal) * x + (a : EReal) * y := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · have hap : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr hpos
    induction x using EReal.rec with
    | bot => exact False.elim (hx rfl)
    | top =>
      rw [EReal.top_add_of_ne_bot hy, EReal.mul_top_of_pos hap,
        EReal.top_add_of_ne_bot (ereal_mul_ne_bot_of_nonneg ha hy)]
    | coe r =>
      induction y using EReal.rec with
      | bot => exact False.elim (hy rfl)
      | top =>
        rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r), EReal.mul_top_of_pos hap,
          EReal.add_top_of_ne_bot (ereal_mul_ne_bot_of_nonneg ha (EReal.coe_ne_bot r))]
      | coe s =>
        rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
          ← EReal.coe_add, mul_add]

private lemma ereal_add_mul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : EReal} (hx : x ≠ ⊥) :
    ((a + b : ℝ) : EReal) * x = (a : EReal) * x + (b : EReal) * x := by
  induction x using EReal.rec with
  | bot => exact False.elim (hx rfl)
  | top =>
    rcases eq_or_lt_of_le ha with rfl | hap
    · simp
    · rcases eq_or_lt_of_le hb with rfl | hbp
      · simp
      · have h1 : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr hap
        have h2 : (0 : EReal) < (b : EReal) := EReal.coe_pos.mpr hbp
        have h3 : (0 : EReal) < ((a + b : ℝ) : EReal) := EReal.coe_pos.mpr (by linarith)
        rw [EReal.mul_top_of_pos h1, EReal.mul_top_of_pos h2, EReal.mul_top_of_pos h3]
        rfl
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, add_mul]

private lemma ereal_mul_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a)
    (f : ι → EReal) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (a : EReal) * ∑ i ∈ s, f i = ∑ i ∈ s, (a : EReal) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      ereal_mul_add_of_nonneg ha (hf x (Finset.mem_insert_self x s))
        (ereal_sum_ne_bot s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma ereal_mul_le_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) {x y : EReal} (hxy : x ≤ y) :
    (a : EReal) * x ≤ (a : EReal) * y := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · exact mul_le_mul_of_nonneg_left hxy (EReal.coe_nonneg.mpr ha)

private lemma g_convex_combo {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥)
    {z₁ z₂ : Fin n → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    secondStageCost W U V v0 b x (t • z₁ + (1 - t) • z₂) ≤
      (t : EReal) * secondStageCost W U V v0 b x z₁ +
        ((1 - t : ℝ) : EReal) * secondStageCost W U V v0 b x z₂ := by
  set g := secondStageCost W U V v0 b x
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
    · simp
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
      by_cases htop1 : g z₁ = ⊤
      · rw [htop1, EReal.mul_top_of_pos (EReal.coe_pos.mpr ht_pos),
          EReal.top_add_of_ne_bot (ereal_mul_ne_bot_of_nonneg (le_of_lt h1t_pos) (hbot z₂))]
        exact le_top
      · by_cases htop2 : g z₂ = ⊤
        · rw [htop2, EReal.mul_top_of_pos (EReal.coe_pos.mpr h1t_pos),
            EReal.add_top_of_ne_bot (ereal_mul_ne_bot_of_nonneg (le_of_lt ht_pos) (hbot z₁))]
          exact le_top
        · have heq1 : ((g z₁).toReal : EReal) = g z₁ := EReal.coe_toReal htop1 (hbot z₁)
          have heq2 : ((g z₂).toReal : EReal) = g z₂ := EReal.coe_toReal htop2 (hbot z₂)
          have hconv := SupermodDRO.g_convex_in_z W U V v0 b x
          have hmem1 : (z₁, (g z₁).toReal) ∈
              {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} := by
            simp [heq1]
          have hmem2 : (z₂, (g z₂).toReal) ∈
              {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} := by
            simp [heq2]
          have hcomb := hconv hmem1 hmem2 (le_of_lt ht_pos) (le_of_lt h1t_pos) (by ring)
          simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
          rw [← heq1, ← heq2, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
          exact hcomb

/-! ### Part 3: Grid points, discrete grid measures, and expectations -/

private def gridPoint {n : ℕ} (μ zl zu : Fin n → ℝ) (w : Fin n → Fin 3) : Fin n → ℝ :=
  fun i => levelValue (μ i) (zl i) (zu i) (w i)

private lemma gridPoint_mem_Icc {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (w : Fin n → Fin 3) :
    gridPoint μ zl zu w ∈ Set.Icc zl zu := by
  constructor
  · intro i
    dsimp [gridPoint, levelValue]
    generalize w i = j
    fin_cases j
    · exact le_rfl
    · exact hsc.ordered.1 i
    · exact le_trans (hsc.ordered.1 i) (hsc.ordered.2 i)
  · intro i
    dsimp [gridPoint, levelValue]
    generalize w i = j
    fin_cases j
    · exact le_trans (hsc.ordered.1 i) (hsc.ordered.2 i)
    · exact hsc.ordered.2 i
    · exact le_rfl

private noncomputable def gridMeasure {n : ℕ} (μ zl zu : Fin n → ℝ)
    (q : (Fin n → Fin 3) → ℝ) : Measure (Fin n → ℝ) :=
  ∑ w : Fin n → Fin 3, ENNReal.ofReal (q w) • Measure.dirac (gridPoint μ zl zu w)

private lemma gridMeasure_apply {n : ℕ} (μ zl zu : Fin n → ℝ)
    (q : (Fin n → Fin 3) → ℝ) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    gridMeasure μ zl zu q s =
      ∑ w : Fin n → Fin 3, ENNReal.ofReal (q w) * s.indicator 1 (gridPoint μ zl zu w) := by
  unfold gridMeasure
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

private lemma gridMeasure_isProbability {n : ℕ} (μ zl zu : Fin n → ℝ)
    (q : (Fin n → Fin 3) → ℝ) (hq_nn : ∀ w, 0 ≤ q w) (hq_sum : ∑ w, q w = 1) :
    IsProbabilityMeasure (gridMeasure μ zl zu q) := by
  constructor
  rw [gridMeasure_apply _ _ _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hq_nn w), hq_sum, ENNReal.ofReal_one]

private lemma gridMeasure_integral {n : ℕ} (μ zl zu : Fin n → ℝ)
    (q : (Fin n → Fin 3) → ℝ) (hq_nn : ∀ w, 0 ≤ q w) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) :
    ∫ z, f z ∂(gridMeasure μ zl zu q) = ∑ w : Fin n → Fin 3, q w * f (gridPoint μ zl zu w) := by
  unfold gridMeasure
  have hint : ∀ w ∈ (Finset.univ : Finset (Fin n → Fin 3)),
      Integrable f (ENNReal.ofReal (q w) • Measure.dirac (gridPoint μ zl zu w)) := by
    intro w _
    have : IsFiniteMeasure (ENNReal.ofReal (q w) • Measure.dirac (gridPoint μ zl zu w)) := by
      refine ⟨?_⟩
      simp [ENNReal.ofReal_lt_top]
    exact Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  rw [integral_finsetSum_measure hint]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hq_nn w), integral_dirac' _ _ hf.stronglyMeasurable,
    smul_eq_mul]

private lemma gridMeasure_expect {n : ℕ} (μ zl zu : Fin n → ℝ)
    (q : (Fin n → Fin 3) → ℝ) (hq_nn : ∀ w, 0 ≤ q w)
    (g : (Fin n → ℝ) → EReal) (hbot : ∀ z, g z ≠ ⊥) :
    DupacovaWets.Consistency.expect (gridMeasure μ zl zu q) g =
      ∑ w : Fin n → Fin 3, (q w : EReal) * g (gridPoint μ zl zu w) := by
  have hlint : ∀ h : (Fin n → ℝ) → ℝ≥0∞,
      ∫⁻ z, h z ∂(gridMeasure μ zl zu q) =
        ∑ w : Fin n → Fin 3, ENNReal.ofReal (q w) * h (gridPoint μ zl zu w) := by
    intro h
    unfold gridMeasure
    rw [lintegral_finsetSum_measure]
    apply Finset.sum_congr rfl
    intro w _
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  unfold DupacovaWets.Consistency.expect
  rw [hlint, hlint]
  by_cases hinf : ∃ w : Fin n → Fin 3, 0 < q w ∧ g (gridPoint μ zl zu w) = ⊤
  · rcases hinf with ⟨w0, hq0, hg0⟩
    have hsum_top :
        ∑ w : Fin n → Fin 3, ENNReal.ofReal (q w) * (g (gridPoint μ zl zu w)).toENNReal = ∞ := by
      rw [ENNReal.sum_eq_top]
      refine ⟨w0, Finset.mem_univ w0, ?_⟩
      rw [hg0, EReal.toENNReal_top, ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.mpr hq0).ne'
    rw [if_pos hsum_top]
    symm
    have hne : ∀ w ∈ (Finset.univ : Finset (Fin n → Fin 3)),
        (q w : EReal) * g (gridPoint μ zl zu w) ≠ ⊥ :=
      fun w _ => ereal_mul_ne_bot_of_nonneg (hq_nn w) (hbot _)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun w => (q w : EReal) * g (gridPoint μ zl zu w)) (Finset.mem_univ w0)
    rw [← hsplit, hg0, EReal.mul_top_of_pos (EReal.coe_pos.mpr hq0),
      EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ (fun w hw => hne w (Finset.mem_of_mem_erase hw)))]
  · push Not at hinf
    have hfin_pos : ∀ w : Fin n → Fin 3,
        ENNReal.ofReal (q w) * (g (gridPoint μ zl zu w)).toENNReal =
          ENNReal.ofReal (q w * max (g (gridPoint μ zl zu w)).toReal 0) := by
      intro w
      rcases eq_or_lt_of_le (hq_nn w) with hq0 | hqp
      · rw [← hq0]; simp
      · have htop := hinf w hqp
        set r := (g (gridPoint μ zl zu w)).toReal
        have heq : (r : EReal) = g (gridPoint μ zl zu w) := EReal.coe_toReal htop (hbot _)
        rw [← heq, ereal_coe_toENNReal, ← ENNReal.ofReal_mul (hq_nn w)]
        by_cases h0 : 0 ≤ r
        · rw [max_eq_left h0]
        · rw [max_eq_right (le_of_not_ge h0), mul_zero,
            ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hq_nn w) (le_of_not_ge h0)),
            ENNReal.ofReal_zero]
    have hfin_neg : ∀ w : Fin n → Fin 3,
        ENNReal.ofReal (q w) * (-g (gridPoint μ zl zu w)).toENNReal =
          ENNReal.ofReal (q w * max (-(g (gridPoint μ zl zu w)).toReal) 0) := by
      intro w
      rcases eq_or_lt_of_le (hq_nn w) with hq0 | hqp
      · rw [← hq0]; simp
      · have htop := hinf w hqp
        set r := (g (gridPoint μ zl zu w)).toReal
        have heq : (r : EReal) = g (gridPoint μ zl zu w) := EReal.coe_toReal htop (hbot _)
        rw [← heq, ← EReal.coe_neg, ereal_coe_toENNReal, ← ENNReal.ofReal_mul (hq_nn w)]
        by_cases h0 : 0 ≤ -r
        · rw [max_eq_left h0]
        · rw [max_eq_right (le_of_not_ge h0), mul_zero,
            ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hq_nn w) (le_of_not_ge h0)),
            ENNReal.ofReal_zero]
    simp_rw [hfin_pos, hfin_neg]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (hq_nn w) (le_max_right _ _)),
      ← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (hq_nn w) (le_max_right _ _))]
    rw [if_neg ENNReal.ofReal_ne_top]
    rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal]
    have hnn1 : 0 ≤ ∑ w : Fin n → Fin 3, q w * max (g (gridPoint μ zl zu w)).toReal 0 :=
      Finset.sum_nonneg (fun w _ => mul_nonneg (hq_nn w) (le_max_right _ _))
    have hnn2 : 0 ≤ ∑ w : Fin n → Fin 3, q w * max (-(g (gridPoint μ zl zu w)).toReal) 0 :=
      Finset.sum_nonneg (fun w _ => mul_nonneg (hq_nn w) (le_max_right _ _))
    rw [max_eq_left hnn1, max_eq_left hnn2, ← EReal.coe_sub]
    have hreal :
        (∑ w : Fin n → Fin 3, q w * max (g (gridPoint μ zl zu w)).toReal 0) -
          (∑ w : Fin n → Fin 3, q w * max (-(g (gridPoint μ zl zu w)).toReal) 0) =
          ∑ w : Fin n → Fin 3, q w * (g (gridPoint μ zl zu w)).toReal := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [← mul_sub]
      congr 1
      by_cases h0 : 0 ≤ (g (gridPoint μ zl zu w)).toReal
      · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (le_of_not_ge h0), max_eq_left (by linarith)]; ring
    rw [hreal, ereal_coe_sum]
    apply Finset.sum_congr rfl
    intro w _
    rcases eq_or_lt_of_le (hq_nn w) with hq0 | hqp
    · rw [← hq0]; simp
    · rw [EReal.coe_mul, EReal.coe_toReal (hinf w hqp) (hbot _)]

private lemma gridMeasure_mem_scenarioSet {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (q : (Fin n → Fin 3) → ℝ)
    (hq_nn : ∀ w, 0 ≤ q w) (hq_sum : ∑ w, q w = 1)
    (hq_marg : ∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
      levelMass (μ i) (δ i) (zl i) (zu i) j) :
    gridMeasure μ zl zu q ∈ scenarioSet μ δ zl zu := by
  refine ⟨gridMeasure_isProbability μ zl zu q hq_nn hq_sum, ?_, ?_, ?_⟩
  · rw [gridMeasure_apply _ _ _ _ measurableSet_Icc]
    have h1 : ∀ w : Fin n → Fin 3,
        (Set.Icc zl zu).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (gridPoint μ zl zu w) = 1 := fun w =>
      Set.indicator_of_mem (gridPoint_mem_Icc hsc w) _
    simp_rw [h1, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hq_nn w), hq_sum, ENNReal.ofReal_one]
  · intro i
    rw [gridMeasure_integral μ zl zu q hq_nn (fun z => z i) (continuous_apply i).measurable]
    have hpart : ∑ w : Fin n → Fin 3, q w * gridPoint μ zl zu w i =
        ∑ j : Fin 3, (∑ w ∈ Finset.univ.filter (fun w => w i = j), q w) *
          levelValue (μ i) (zl i) (zu i) j := by
      have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Fin 3)))
        (g := fun w : Fin n → Fin 3 => w i) (fun _ _ => Finset.mem_univ _)
        (f := fun w => q w * gridPoint μ zl zu w i)
      rw [← this]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w hw
      have hwi : w i = j := (Finset.mem_filter.mp hw).2
      simp [gridPoint, hwi]
    rw [hpart]
    simp_rw [hq_marg i]
    exact levelMass_mean hsc i
  · intro i
    rw [gridMeasure_integral μ zl zu q hq_nn (fun z => |z i - μ i|)
      (((continuous_apply i).sub continuous_const).abs).measurable]
    have hpart : ∑ w : Fin n → Fin 3, q w * |gridPoint μ zl zu w i - μ i| =
        ∑ j : Fin 3, (∑ w ∈ Finset.univ.filter (fun w => w i = j), q w) *
          |levelValue (μ i) (zl i) (zu i) j - μ i| := by
      have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Fin 3)))
        (g := fun w : Fin n → Fin 3 => w i) (fun _ _ => Finset.mem_univ _)
        (f := fun w => q w * |gridPoint μ zl zu w i - μ i|)
      rw [← this]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w hw
      have hwi : w i = j := (Finset.mem_filter.mp hw).2
      simp [gridPoint, hwi]
    rw [hpart]
    simp_rw [hq_marg i]
    exact levelMass_mad hsc i

private lemma gridMeasure_marginals {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (q : (Fin n → Fin 3) → ℝ)
    (hq_nn : ∀ w, 0 ≤ q w) (hq_sum : ∑ w, q w = 1)
    (hq_marg : ∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
      levelMass (μ i) (δ i) (zl i) (zu i) j) :
    ∀ i, (zl i < zu i →
        (gridMeasure μ zl zu q {z | z i = zl i}).toReal =
          deltaHat (μ i) (δ i) (zl i) (zu i) / (2 * (μ i - zl i)) ∧
        (gridMeasure μ zl zu q {z | z i = μ i}).toReal =
          1 - deltaHat (μ i) (δ i) (zl i) (zu i) * (zu i - zl i) /
            (2 * (zu i - μ i) * (μ i - zl i)) ∧
        (gridMeasure μ zl zu q {z | z i = zu i}).toReal =
          deltaHat (μ i) (δ i) (zl i) (zu i) / (2 * (zu i - μ i)) ∧
        gridMeasure μ zl zu q {z | z i ≠ zl i ∧ z i ≠ μ i ∧ z i ≠ zu i} = 0) ∧
      (zl i = zu i → gridMeasure μ zl zu q {z | z i = μ i} = 1) := by
  intro i
  constructor
  · intro hlt
    obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    have hmeas_eq : ∀ c : ℝ, MeasurableSet {z : Fin n → ℝ | z i = c} := fun c =>
      isClosed_eq (continuous_apply i) continuous_const |>.measurableSet
    have hval : ∀ (j : Fin 3) (c : ℝ),
        (∀ w : Fin n → Fin 3, gridPoint μ zl zu w i = c ↔ w i = j) →
        (gridMeasure μ zl zu q {z | z i = c}).toReal =
          levelMass (μ i) (δ i) (zl i) (zu i) j := by
      intro j c hiff
      rw [gridMeasure_apply _ _ _ _ (hmeas_eq c)]
      have hterm : ∀ w : Fin n → Fin 3,
          ENNReal.ofReal (q w) * ({z : Fin n → ℝ | z i = c}).indicator 1 (gridPoint μ zl zu w) =
            if w i = j then ENNReal.ofReal (q w) else 0 := by
        intro w
        by_cases hw : w i = j
        · have hmem : gridPoint μ zl zu w ∈ {z : Fin n → ℝ | z i = c} := (hiff w).mpr hw
          rw [if_pos hw, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        · have hnot : gridPoint μ zl zu w ∉ {z : Fin n → ℝ | z i = c} := mt (hiff w).mp hw
          rw [if_neg hw, Set.indicator_of_notMem hnot, mul_zero]
      simp_rw [hterm, ← Finset.sum_filter,
        ← ENNReal.ofReal_sum_of_nonneg (fun w _ => hq_nn w), hq_marg i j,
        ENNReal.toReal_ofReal (levelMass_nonneg hsc i j)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hval 0 (zl i) (fun w => by
        dsimp [gridPoint, levelValue]
        generalize w i = j; fin_cases j <;> simp [ne_of_gt hl, ne_of_gt hlt])
      simpa [levelMass, hlt] using h
    · have h := hval 1 (μ i) (fun w => by
        dsimp [gridPoint, levelValue]
        generalize w i = j; fin_cases j <;> simp [ne_of_lt hl, ne_of_gt hu])
      simpa [levelMass, hlt] using h
    · have h := hval 2 (zu i) (fun w => by
        dsimp [gridPoint, levelValue]
        generalize w i = j; fin_cases j <;> simp [ne_of_lt hlt, ne_of_lt hu])
      simpa [levelMass, hlt] using h
    · have hmeas_ne : MeasurableSet {z : Fin n → ℝ | z i ≠ zl i ∧ z i ≠ μ i ∧ z i ≠ zu i} :=
        ((hmeas_eq (zl i)).compl.inter ((hmeas_eq (μ i)).compl.inter (hmeas_eq (zu i)).compl))
      rw [gridMeasure_apply _ _ _ _ hmeas_ne]
      apply Finset.sum_eq_zero
      intro w _
      have hnot : gridPoint μ zl zu w ∉ {z : Fin n → ℝ | z i ≠ zl i ∧ z i ≠ μ i ∧ z i ≠ zu i} := by
        dsimp [gridPoint, levelValue]
        generalize w i = j; fin_cases j <;> simp
      rw [Set.indicator_of_notMem hnot, mul_zero]
  · intro heq
    have hnot : ¬ zl i < zu i := not_lt.mpr (le_of_eq heq.symm)
    obtain ⟨h1, h2⟩ := eq_of_not_lt hsc hnot
    have hmeas : MeasurableSet {z : Fin n → ℝ | z i = μ i} :=
      isClosed_eq (continuous_apply i) continuous_const |>.measurableSet
    rw [gridMeasure_apply _ _ _ _ hmeas]
    have hall : ∀ w : Fin n → Fin 3, gridPoint μ zl zu w i = μ i := fun w => by
      dsimp [gridPoint, levelValue]
      generalize w i = j; fin_cases j <;> simp [h1, h2]
    have hind : ∀ w : Fin n → Fin 3,
        ({z : Fin n → ℝ | z i = μ i}).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (gridPoint μ zl zu w) = 1 :=
      fun w => Set.indicator_of_mem (show gridPoint μ zl zu w ∈ {z : Fin n → ℝ | z i = μ i} from hall w) _
    simp_rw [hind, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hq_nn w), hq_sum, ENNReal.ofReal_one]

/-! ### Part 4: 1D & nD Balayage kernel and `expect P g ≤ expect Q g` -/

private noncomputable def kWeight {n : ℕ} (μ zl zu : Fin n → ℝ) (i : Fin n) (s : ℝ) : Fin 3 → ℝ :=
  if zl i < zu i then
    let s' := max (zl i) (min (zu i) s)
    let w0 := max 0 ((μ i - s') / (μ i - zl i))
    let w2 := max 0 ((s' - μ i) / (zu i - μ i))
    ![w0, 1 - w0 - w2, w2]
  else ![1, 0, 0]

private lemma kWeight_nonneg {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) (s : ℝ) (j : Fin 3) :
    0 ≤ kWeight μ zl zu i s j := by
  unfold kWeight
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    set s' := max (zl i) (min (zu i) s)
    have hsl : zl i ≤ s' := le_max_left _ _
    have hsu : s' ≤ zu i := max_le (le_of_lt hlt) (min_le_left _ _)
    fin_cases j
    · exact le_max_left _ _
    · dsimp
      by_cases hsm : s' ≤ μ i
      · have hw0 : max 0 ((μ i - s') / (μ i - zl i)) = (μ i - s') / (μ i - zl i) :=
          max_eq_right (div_nonneg (by linarith) (by linarith))
        have hw2 : max 0 ((s' - μ i) / (zu i - μ i)) = 0 :=
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hw0, hw2, sub_zero]
        have : (μ i - s') / (μ i - zl i) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith)
        linarith
      · have hw0 : max 0 ((μ i - s') / (μ i - zl i)) = 0 :=
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have hw2 : max 0 ((s' - μ i) / (zu i - μ i)) = (s' - μ i) / (zu i - μ i) :=
          max_eq_right (div_nonneg (by linarith) (by linarith))
        rw [hw0, hw2, sub_zero]
        have : (s' - μ i) / (zu i - μ i) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith)
        linarith
    · exact le_max_left _ _
  · fin_cases j <;> norm_num

private lemma kWeight_sum {n : ℕ} (μ zl zu : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    ∑ j : Fin 3, kWeight μ zl zu i s j = 1 := by
  rw [Fin.sum_univ_three]
  unfold kWeight
  split_ifs <;> dsimp <;> ring

private lemma kWeight_le_one {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) (s : ℝ) (j : Fin 3) :
    kWeight μ zl zu i s j ≤ 1 := by
  rw [← kWeight_sum μ zl zu i s]
  exact Finset.single_le_sum (fun j' _ => kWeight_nonneg hsc i s j') (Finset.mem_univ j)

private lemma kWeight_continuous {n : ℕ} (μ zl zu : Fin n → ℝ) (i : Fin n) (j : Fin 3) :
    Continuous (fun s => kWeight μ zl zu i s j) := by
  unfold kWeight
  split_ifs with hlt
  · have hs' : Continuous (fun s : ℝ => max (zl i) (min (zu i) s)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hw0 : Continuous (fun s : ℝ => max 0 ((μ i - max (zl i) (min (zu i) s)) / (μ i - zl i))) :=
      continuous_const.max ((continuous_const.sub hs').div_const _)
    have hw2 : Continuous (fun s : ℝ => max 0 ((max (zl i) (min (zu i) s) - μ i) / (zu i - μ i))) :=
      continuous_const.max ((hs'.sub continuous_const).div_const _)
    fin_cases j
    · exact hw0
    · exact (continuous_const.sub hw0).sub hw2
    · exact hw2
  · fin_cases j <;> exact continuous_const

private lemma g_balayage_1d {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ) {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥)
    (z : Fin n → ℝ) (i : Fin n) (hz : z i ∈ Set.Icc (zl i) (zu i)) :
    secondStageCost W U V v0 b x z ≤
      ∑ j : Fin 3, (kWeight μ zl zu i (z i) j : EReal) *
        secondStageCost W U V v0 b x
          (Function.update z i (levelValue (μ i) (zl i) (zu i) j)) := by
  set g := secondStageCost W U V v0 b x
  rw [Fin.sum_univ_three]
  have hlv := vec3_eval (zl i) (μ i) (zu i)
  unfold kWeight levelValue
  rw [hlv.1, hlv.2.1, hlv.2.2]
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    have hs' : max (zl i) (min (zu i) (z i)) = z i := by
      rw [min_eq_right hz.2, max_eq_right hz.1]
    set w0 := max 0 ((μ i - z i) / (μ i - zl i))
    set w2 := max 0 ((z i - μ i) / (zu i - μ i))
    have hkw := vec3_eval w0 (1 - w0 - w2) w2
    simp only [hs']
    rw [show max 0 ((μ i - z i) / (μ i - zl i)) = w0 from rfl,
      show max 0 ((z i - μ i) / (zu i - μ i)) = w2 from rfl,
      hkw.1, hkw.2.1, hkw.2.2]
    by_cases hsm : z i ≤ μ i
    · have hw0 : w0 = (μ i - z i) / (μ i - zl i) :=
        max_eq_right (div_nonneg (by linarith) (by linarith))
      have hw2 : w2 = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      rw [hw0, hw2, sub_zero, EReal.coe_zero, zero_mul, add_zero]
      set t := (μ i - z i) / (μ i - zl i)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz.1])
      have hcomb : t • Function.update z i (zl i) + (1 - t) • Function.update z i (μ i) = z := by
        ext k
        by_cases hk : k = i
        · subst hk
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, t]
          have hne : μ k - zl k ≠ 0 := by linarith
          field_simp; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hk]
          ring
      conv_lhs => rw [← hcomb]
      exact g_convex_combo W U V v0 b x hbot ht0 ht1
    · have hw0 : w0 = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hw2 : w2 = (z i - μ i) / (zu i - μ i) :=
        max_eq_right (div_nonneg (by linarith) (by linarith))
      rw [hw0, hw2, sub_zero, EReal.coe_zero, zero_mul, zero_add]
      set t := (z i - μ i) / (zu i - μ i)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz.2])
      have hcomb : t • Function.update z i (zu i) + (1 - t) • Function.update z i (μ i) = z := by
        ext k
        by_cases hk : k = i
        · subst hk
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, t]
          have hne : zu k - μ k ≠ 0 := by linarith
          field_simp; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hk]
          ring
      conv_lhs => rw [← hcomb]
      conv_rhs => rw [add_comm]
      exact g_convex_combo W U V v0 b x hbot ht0 ht1
  · obtain ⟨h1, h2⟩ := eq_of_not_lt hsc hlt
    have hzi : z i = zl i := le_antisymm (by linarith [hz.2]) hz.1
    have hkw := vec3_eval (1 : ℝ) 0 0
    have hupd : Function.update z i (zl i) = z := by rw [← hzi, Function.update_eq_self]
    rw [hkw.1, hkw.2.1, hkw.2.2, EReal.coe_one, one_mul, EReal.coe_zero, zero_mul, zero_mul,
      add_zero, add_zero, hupd]

private noncomputable def prodWeight {n : ℕ} (μ zl zu : Fin n → ℝ)
    (w : Fin n → Fin 3) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, kWeight μ zl zu i (z i) (w i)

private lemma prodWeight_nonneg {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (w : Fin n → Fin 3) (z : Fin n → ℝ) :
    0 ≤ prodWeight μ zl zu w z :=
  Finset.prod_nonneg fun i _ => kWeight_nonneg hsc i (z i) (w i)

private lemma prodWeight_sum {n : ℕ} (μ zl zu : Fin n → ℝ) (z : Fin n → ℝ) :
    ∑ w : Fin n → Fin 3, prodWeight μ zl zu w z = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum (fun i j => kWeight μ zl zu i (z i) j)]
  simp [kWeight_sum]

private lemma prodWeight_le_one {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (w : Fin n → Fin 3) (z : Fin n → ℝ) :
    prodWeight μ zl zu w z ≤ 1 := by
  rw [← prodWeight_sum μ zl zu z]
  exact Finset.single_le_sum (fun u _ => prodWeight_nonneg hsc u z) (Finset.mem_univ w)

private lemma prodWeight_continuous {n : ℕ} (μ zl zu : Fin n → ℝ) (w : Fin n → Fin 3) :
    Continuous (prodWeight μ zl zu w) :=
  continuous_finsetProd _ fun i _ => (kWeight_continuous μ zl zu i (w i)).comp (continuous_apply i)

private lemma prodWeight_marginal {n : ℕ} (μ zl zu : Fin n → ℝ) (z : Fin n → ℝ)
    (i : Fin n) (j : Fin 3) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = j), prodWeight μ zl zu w z =
      kWeight μ zl zu i (z i) j := by
  let p' : Fin n → Fin 3 → ℝ :=
    fun k l => if k = i then (if l = j then kWeight μ zl zu i (z i) j else 0)
      else kWeight μ zl zu k (z k) l
  have h1 : ∀ w : Fin n → Fin 3,
      (if w i = j then prodWeight μ zl zu w z else 0) = ∏ k : Fin n, p' k (w k) := by
    intro w
    by_cases hw : w i = j
    · rw [if_pos hw]
      unfold prodWeight
      apply Finset.prod_congr rfl
      intro k _
      dsimp [p']
      split_ifs with hk hl
      · subst hk; rw [hw]
      · subst hk; exact False.elim (hl hw)
      · rfl
    · rw [if_neg hw]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [p', hw]
  rw [Finset.sum_filter]
  simp_rw [h1]
  rw [← Fintype.prod_sum p']
  have h2 : ∀ k : Fin n, ∑ l : Fin 3, p' k l =
      if k = i then kWeight μ zl zu i (z i) j else 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [p']
    · simp [p', hk, kWeight_sum]
  simp_rw [h2]
  simp

private lemma g_balayage_nd_aux {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ) {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥) :
    ∀ (k : ℕ) (hk : k ≤ n) (z : Fin n → ℝ), z ∈ Set.Icc zl zu →
      secondStageCost W U V v0 b x z ≤
        ∑ w : Fin k → Fin 3,
          ((∏ i : Fin k, kWeight μ zl zu ⟨i.1, lt_of_lt_of_le i.2 hk⟩
              (z ⟨i.1, lt_of_lt_of_le i.2 hk⟩) (w i) : ℝ) : EReal) *
          secondStageCost W U V v0 b x
            (fun i => if h : i.1 < k then
              levelValue (μ i) (zl i) (zu i) (w ⟨i.1, h⟩) else z i) := by
  intro k
  induction k with
  | zero =>
    intro _ z _
    rw [Finset.univ_unique, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, EReal.coe_one, one_mul,
      Nat.not_lt_zero, dite_false]
    exact le_rfl
  | succ k ih =>
    intro hk z hz
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hk_le : k ≤ n := Nat.le_of_lt hk_lt
    let idx : Fin n := ⟨k, hk_lt⟩
    set g := secondStageCost W U V v0 b x
    have hstep1 := g_balayage_1d W U V v0 b x hsc hbot z idx ⟨hz.1 idx, hz.2 idx⟩
    have hstep2 :
        ∑ j : Fin 3, (kWeight μ zl zu idx (z idx) j : EReal) *
          g (Function.update z idx (levelValue (μ idx) (zl idx) (zu idx) j)) ≤
        ∑ j : Fin 3, (kWeight μ zl zu idx (z idx) j : EReal) *
          ∑ w : Fin k → Fin 3,
            ((∏ i : Fin k, kWeight μ zl zu ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
                (z ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩) (w i) : ℝ) : EReal) *
            g (fun i => if h : i.1 < k then
                levelValue (μ i) (zl i) (zu i) (w ⟨i.1, h⟩)
              else if i = idx then levelValue (μ idx) (zl idx) (zu idx) j
              else z i) := by
      apply Finset.sum_le_sum
      intro j _
      apply ereal_mul_le_mul_of_nonneg (kWeight_nonneg hsc idx (z idx) j)
      let z' := Function.update z idx (levelValue (μ idx) (zl idx) (zu idx) j)
      have hz' : z' ∈ Set.Icc zl zu := by
        constructor
        · intro i
          by_cases hi : i = idx
          · subst hi; dsimp [z', levelValue]; rw [Function.update_self]
            fin_cases j
            · exact le_rfl
            · exact hsc.ordered.1 idx
            · exact le_trans (hsc.ordered.1 idx) (hsc.ordered.2 idx)
          · dsimp [z']; rw [Function.update_of_ne hi]; exact hz.1 i
        · intro i
          by_cases hi : i = idx
          · subst hi; dsimp [z', levelValue]; rw [Function.update_self]
            fin_cases j
            · exact le_trans (hsc.ordered.1 idx) (hsc.ordered.2 idx)
            · exact hsc.ordered.2 idx
            · exact le_rfl
          · dsimp [z']; rw [Function.update_of_ne hi]; exact hz.2 i
      have hih := ih hk_le z' hz'
      refine le_trans hih (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      · congr 1
        apply Finset.prod_congr rfl
        intro i _
        have hne : (⟨i.1, lt_of_lt_of_le i.2 hk_le⟩ : Fin n) ≠ idx := by
          intro heq
          have := congr_arg Fin.val heq
          dsimp [idx] at this
          omega
        simp [z', Function.update_of_ne hne]
      · congr 1
        ext i
        by_cases hlt : i.1 < k
        · simp [hlt]
        · by_cases hi : i = idx
          · subst hi; simp [hlt, z']
          · simp [hlt, hi, z']
    refine le_trans hstep1 (le_trans hstep2 ?_)
    -- Distribute and reindex via Fin.snoc equivalence `(Fin k → Fin 3) × Fin 3 ≃ (Fin (k + 1) → Fin 3)`
    have hdist : ∀ j : Fin 3,
        (kWeight μ zl zu idx (z idx) j : EReal) *
          ∑ w : Fin k → Fin 3,
            ((∏ i : Fin k, kWeight μ zl zu ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
                (z ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩) (w i) : ℝ) : EReal) *
            g (fun i => if h : i.1 < k then
                levelValue (μ i) (zl i) (zu i) (w ⟨i.1, h⟩)
              else if i = idx then levelValue (μ idx) (zl idx) (zu idx) j
              else z i) =
        ∑ w : Fin k → Fin 3,
          ((kWeight μ zl zu idx (z idx) j *
              ∏ i : Fin k, kWeight μ zl zu ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
                (z ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩) (w i) : ℝ) : EReal) *
          g (fun i => if h : i.1 < k then
              levelValue (μ i) (zl i) (zu i) (w ⟨i.1, h⟩)
            else if i = idx then levelValue (μ idx) (zl idx) (zu idx) j
            else z i) := by
      intro j
      rw [ereal_mul_sum_of_nonneg _ (kWeight_nonneg hsc idx (z idx) j)]
      · apply Finset.sum_congr rfl
        intro w _
        rw [← mul_assoc, ← EReal.coe_mul]
      · intro w _
        exact ereal_mul_ne_bot_of_nonneg
          (Finset.prod_nonneg fun i _ => kWeight_nonneg hsc _ _ _) (hbot _)
    simp_rw [hdist]
    rw [← Fintype.sum_prod_type']
    let e : (Fin (k + 1) → Fin 3) ≃ Fin 3 × (Fin k → Fin 3) :=
      { toFun := fun w => (w (Fin.last k), fun i => w i.castSucc)
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun w => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun ⟨j, w⟩ => by
          ext
          · simp
          · simp }
    rw [← e.sum_comp]
    apply le_of_eq
    symm
    apply Finset.sum_congr rfl
    intro w _
    dsimp [e]
    congr 1
    · congr 1
      rw [Fin.prod_univ_castSucc, mul_comm]
      rfl
    · congr 1
      ext i
      by_cases h1 : i.1 < k
      · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
        simp [h1, h2]
      · by_cases h2 : i.1 < k + 1
        · have hik : i = idx := Fin.ext (by dsimp [idx]; omega)
          subst hik
          simp only [h1, h2, dite_false, dite_true, if_true]
          rfl
        · have hne : i ≠ idx := fun heq => h2 (by rw [heq]; dsimp [idx]; omega)
          simp [h1, h2, hne]

private lemma g_balayage_nd {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ) {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥)
    {z : Fin n → ℝ} (hz : z ∈ Set.Icc zl zu) :
    secondStageCost W U V v0 b x z ≤
      ∑ w : Fin n → Fin 3,
        (prodWeight μ zl zu w z : EReal) *
        secondStageCost W U V v0 b x (gridPoint μ zl zu w) := by
  have h := g_balayage_nd_aux W U V v0 b x hsc hbot n le_rfl z hz
  refine le_trans h (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  · congr 1
    ext i
    simp [gridPoint, i.2]

private lemma expect_le_integral_of_ae_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) (g : α → EReal) (h : α → ℝ)
    (hh : Integrable h P) (hle : ∀ᵐ a ∂P, g a ≤ (h a : EReal)) :
    DupacovaWets.Consistency.expect P g ≤ ((∫ a, h a ∂P : ℝ) : EReal) := by
  have hpos_le : ∀ᵐ a ∂P, (g a).toENNReal ≤ ENNReal.ofReal (h a) := by
    filter_upwards [hle] with a ha
    have := EReal.toENNReal_le_toENNReal ha
    simpa [EReal.toENNReal_coe] using this
  have hneg_le : ∀ᵐ a ∂P, ENNReal.ofReal (-h a) ≤ (-g a).toENNReal := by
    filter_upwards [hle] with a ha
    have hneg : (-h a : EReal) ≤ -g a := by
      rw [← EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr ha
    have := EReal.toENNReal_le_toENNReal hneg
    simpa [EReal.toENNReal_coe] using this
  have hint_pos : ∫⁻ a, ENNReal.ofReal (h a) ∂P < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun a => ?_) hh.2
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hint_neg : ∫⁻ a, ENNReal.ofReal (-h a) ∂P < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun a => ?_) hh.neg.2
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hgp_le : ∫⁻ a, (g a).toENNReal ∂P ≤ ∫⁻ a, ENNReal.ofReal (h a) ∂P :=
    lintegral_mono_ae hpos_le
  have hgn_ge : ∫⁻ a, ENNReal.ofReal (-h a) ∂P ≤ ∫⁻ a, (-g a).toENNReal ∂P :=
    lintegral_mono_ae hneg_le
  have hgp_lt : ∫⁻ a, (g a).toENNReal ∂P < ∞ := lt_of_le_of_lt hgp_le hint_pos
  unfold DupacovaWets.Consistency.expect
  rw [if_neg hgp_lt.ne]
  have hint_eq : ((∫ a, h a ∂P : ℝ) : EReal) =
      ((∫⁻ a, ENNReal.ofReal (h a) ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ a, ENNReal.ofReal (-h a) ∂P : ℝ≥0∞) : EReal) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh]
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal hint_pos.ne, EReal.coe_ennreal_toReal hint_neg.ne]
  rw [hint_eq]
  by_cases hgn_top : ∫⁻ a, (-g a).toENNReal ∂P = ∞
  · rw [hgn_top, EReal.coe_ennreal_top]
    have hsub_bot : ((∫⁻ a, (g a).toENNReal ∂P : ℝ≥0∞) : EReal) - ⊤ = ⊥ := by
      rw [← EReal.coe_ennreal_toReal hgp_lt.ne]
      exact EReal.sub_top _
    rw [hsub_bot]
    exact bot_le
  · rw [← EReal.coe_ennreal_toReal hgp_lt.ne, ← EReal.coe_ennreal_toReal hgn_top,
      ← EReal.coe_ennreal_toReal hint_pos.ne, ← EReal.coe_ennreal_toReal hint_neg.ne,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have r1 : (∫⁻ a, (g a).toENNReal ∂P).toReal ≤ (∫⁻ a, ENNReal.ofReal (h a) ∂P).toReal :=
      ENNReal.toReal_mono hint_pos.ne hgp_le
    have r2 : (∫⁻ a, ENNReal.ofReal (-h a) ∂P).toReal ≤ (∫⁻ a, (-g a).toENNReal ∂P).toReal :=
      ENNReal.toReal_mono hgn_top hgn_ge
    linarith

private lemma balayage_step1 {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ) {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥)
    {P : Measure (Fin n → ℝ)} (hP : P ∈ scenarioSet μ δ zl zu) :
    let q : (Fin n → Fin 3) → ℝ := fun w => ∫ z, prodWeight μ zl zu w z ∂P
    (∀ w, 0 ≤ q w) ∧ ∑ w, q w = 1 ∧
    DupacovaWets.Consistency.expect P (secondStageCost W U V v0 b x) ≤
      DupacovaWets.Consistency.expect (gridMeasure μ zl zu q) (secondStageCost W U V v0 b x) ∧
    (∀ i, ∃ d : ℝ, 0 ≤ d ∧ d ≤ deltaHat (μ i) (δ i) (zl i) (zu i) ∧
      (zl i < zu i →
        ∑ w ∈ Finset.univ.filter (fun w => w i = 0), q w = d / (2 * (μ i - zl i)) ∧
        ∑ w ∈ Finset.univ.filter (fun w => w i = 1), q w =
          1 - d * (zu i - zl i) / (2 * (zu i - μ i) * (μ i - zl i)) ∧
        ∑ w ∈ Finset.univ.filter (fun w => w i = 2), q w = d / (2 * (zu i - μ i))) ∧
      (¬ zl i < zu i → ∀ j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
        levelMass (μ i) (δ i) (zl i) (zu i) j)) := by
  rcases hP with ⟨hP_prob, hP_supp, hP_mean, hP_mad⟩
  have : IsProbabilityMeasure P := hP_prob
  intro q
  have hW_int : ∀ w, Integrable (prodWeight μ zl zu w) P := fun w =>
    Integrable.of_bound (prodWeight_continuous μ zl zu w).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prodWeight_nonneg hsc w z)]
        exact prodWeight_le_one hsc w z)
  have hq_nn : ∀ w, 0 ≤ q w := fun w =>
    integral_nonneg fun z => prodWeight_nonneg hsc w z
  have hq_sum : ∑ w, q w = 1 := by
    dsimp [q]
    rw [← integral_finsetSum _ (fun w _ => hW_int w)]
    simp [prodWeight_sum]
  have hae_supp : ∀ᵐ z ∂P, z ∈ Set.Icc zl zu := by
    rw [ae_iff]
    have hmeas : MeasurableSet (Set.Icc zl zu) := measurableSet_Icc
    have hcomp : P (Set.Icc zl zu)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hmeas]
      exact hP_supp
    simpa [Set.compl_def] using hcomp
  have hexp_le :
      DupacovaWets.Consistency.expect P (secondStageCost W U V v0 b x) ≤
        DupacovaWets.Consistency.expect (gridMeasure μ zl zu q) (secondStageCost W U V v0 b x) := by
    rw [gridMeasure_expect μ zl zu q hq_nn _ hbot]
    by_cases hinf : ∃ w, 0 < q w ∧ secondStageCost W U V v0 b x (gridPoint μ zl zu w) = ⊤
    · rcases hinf with ⟨w0, hq0, hg0⟩
      have hne : ∀ w ∈ (Finset.univ : Finset (Fin n → Fin 3)),
          (q w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w) ≠ ⊥ :=
        fun w _ => ereal_mul_ne_bot_of_nonneg (hq_nn w) (hbot _)
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun w => (q w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w))
        (Finset.mem_univ w0)
      rw [← hsplit, hg0, EReal.mul_top_of_pos (EReal.coe_pos.mpr hq0),
        EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ (fun w hw => hne w (Finset.mem_of_mem_erase hw)))]
      exact le_top
    · push Not at hinf
      have hae_zero : ∀ w, q w = 0 → ∀ᵐ z ∂P, prodWeight μ zl zu w z = 0 := by
        intro w hqw
        exact (integral_eq_zero_iff_of_nonneg (fun z => prodWeight_nonneg hsc w z) (hW_int w)).mp hqw
      have hae_all : ∀ᵐ z ∂P, z ∈ Set.Icc zl zu ∧ ∀ w, q w = 0 → prodWeight μ zl zu w z = 0 := by
        rw [Filter.eventually_and]
        refine ⟨hae_supp, ?_⟩
        rw [Filter.eventually_all]
        intro w
        by_cases hqw : q w = 0
        · filter_upwards [hae_zero w hqw] with z hz _
          exact hz
        · exact Filter.Eventually.of_forall fun _ h => False.elim (hqw h)
      let c : (Fin n → Fin 3) → ℝ := fun w =>
        if 0 < q w then (secondStageCost W U V v0 b x (gridPoint μ zl zu w)).toReal else 0
      let h : (Fin n → ℝ) → ℝ := fun z => ∑ w, prodWeight μ zl zu w z * c w
      have hh_int : Integrable h P :=
        integrable_finsetSum _ fun w _ => (hW_int w).mul_const (c w)
      have hle_ae : ∀ᵐ z ∂P, secondStageCost W U V v0 b x z ≤ (h z : EReal) := by
        filter_upwards [hae_all] with z ⟨hz_icc, hz_zero⟩
        refine le_trans (g_balayage_nd W U V v0 b x hsc hbot hz_icc) ?_
        dsimp [h]
        rw [ereal_coe_sum]
        apply Finset.sum_le_sum
        intro w _
        rcases eq_or_lt_of_le (hq_nn w) with hq0 | hqp
        · have hwz := hz_zero w hq0.symm
          simp [hwz]
        · rw [EReal.coe_mul]
          dsimp [c]
          rw [if_pos hqp, EReal.coe_toReal (hinf w hqp) (hbot _)]
      refine le_trans (expect_le_integral_of_ae_le P _ h hh_int hle_ae) ?_
      have hint_h : ∫ z, h z ∂P = ∑ w, q w * c w := by
        dsimp [h, q]
        rw [integral_finsetSum _ (fun w _ => (hW_int w).mul_const (c w))]
        apply Finset.sum_congr rfl
        intro w _
        exact integral_mul_const _ _
      rw [hint_h, ereal_coe_sum]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro w _
      rcases eq_or_lt_of_le (hq_nn w) with hq0 | hqp
      · rw [← hq0]; simp
      · rw [EReal.coe_mul]
        dsimp [c]; rw [if_pos hqp, EReal.coe_toReal (hinf w hqp) (hbot _)]
  refine ⟨hq_nn, hq_sum, hexp_le, ?_⟩
  intro i
  have hmarg_int : ∀ j : Fin 3,
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = j), q w =
        ∫ z, kWeight μ zl zu i (z i) j ∂P := by
    intro j
    dsimp [q]
    rw [← integral_finsetSum _ (fun w _ => hW_int w)]
    congr 1; ext z
    exact prodWeight_marginal μ zl zu z i j
  by_cases hlt : zl i < zu i
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    let d : ℝ := ∫ z, |z i - μ i| ∂P
    have hd_nn : 0 ≤ d := integral_nonneg fun z => abs_nonneg _
    have hd_le_δ : d ≤ δ i := hP_mad i
    have hd_le_max : d ≤ 2 * (zu i - μ i) * (μ i - zl i) / (zu i - zl i) := by
      let Pi : Measure ℝ := P.map (fun z => z i)
      have hm_proj : Measurable (fun z : Fin n → ℝ => z i) := (continuous_apply i).measurable
      have hPi_prob : IsProbabilityMeasure Pi := Measure.isProbabilityMeasure_map hm_proj.aemeasurable
      have hPi_supp : Pi (Set.Icc (zl i) (zu i)) = 1 := by
        dsimp [Pi]
        rw [Measure.map_apply hm_proj measurableSet_Icc]
        apply le_antisymm
        · exact prob_le_one
        · rw [← hP_supp]
          exact measure_mono fun z hz => ⟨hz.1 i, hz.2 i⟩
      have hPi_mean : ∫ t, t ∂Pi = μ i := by
        dsimp [Pi]
        change ∫ t, (id : ℝ → ℝ) t ∂Measure.map (fun z => z i) P = μ i
        rw [integral_map hm_proj.aemeasurable aestronglyMeasurable_id]
        exact hP_mean i
      have hPi_mad : ∫ t, |t - μ i| ∂Pi = d := by
        dsimp [Pi, d]
        exact integral_map hm_proj.aemeasurable
          (f := fun t : ℝ => |t - μ i|)
          ((continuous_id.sub continuous_const).abs.aestronglyMeasurable)
      rw [← hPi_mad]
      exact (SupermodDRO.max_mad (zl i) (zu i) (μ i) hlt ⟨hsc.ordered.1 i, hsc.ordered.2 i⟩).1
        Pi hPi_prob hPi_supp hPi_mean
    have hd_le_hat : d ≤ deltaHat (μ i) (δ i) (zl i) (zu i) :=
      le_min hd_le_δ hd_le_max
    -- Compute ∫ max 0 (μ i - z i) and ∫ max 0 (z i - μ i)
    have hzi_int : Integrable (fun z : Fin n → ℝ => z i) P := by
      have hbd : ∀ᵐ z ∂P, ‖z i‖ ≤ max |zl i| |zu i| := by
        filter_upwards [hae_supp] with z hz
        rw [Real.norm_eq_abs, abs_le]
        have h1 : -max |zl i| |zu i| ≤ zl i := by
          have := neg_abs_le (zl i); linarith [le_max_left |zl i| |zu i|]
        have h2 : zu i ≤ max |zl i| |zu i| := le_trans (le_abs_self _) (le_max_right _ _)
        exact ⟨le_trans h1 (hz.1 i), le_trans (hz.2 i) h2⟩
      exact Integrable.of_bound (continuous_apply i).aestronglyMeasurable _ hbd
    have hdiff_int : Integrable (fun z : Fin n → ℝ => z i - μ i) P :=
      hzi_int.sub (integrable_const _)
    have hpos_int : Integrable (fun z : Fin n → ℝ => max 0 (z i - μ i)) P :=
      (integrable_const 0).sup hdiff_int
    have hneg_int : Integrable (fun z : Fin n → ℝ => max 0 (μ i - z i)) P :=
      (integrable_const 0).sup ((integrable_const _).sub hzi_int)
    have hsub_eq : ∫ z, max 0 (z i - μ i) ∂P - ∫ z, max 0 (μ i - z i) ∂P = 0 := by
      rw [← integral_sub hpos_int hneg_int]
      have hpt : (fun z : Fin n → ℝ => max 0 (z i - μ i) - max 0 (μ i - z i)) =
          fun z => z i - μ i := by
        ext z
        by_cases h0 : z i ≤ μ i
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [hpt, integral_sub hzi_int (integrable_const _), hP_mean i, integral_const,
        probReal_univ, one_smul, sub_self]
    have hadd_eq : ∫ z, max 0 (z i - μ i) ∂P + ∫ z, max 0 (μ i - z i) ∂P = d := by
      rw [← integral_add hpos_int hneg_int]
      dsimp [d]
      congr 1; ext z
      by_cases h0 : z i ≤ μ i
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_pos (by linarith)]; ring
    have hneg_val : ∫ z, max 0 (μ i - z i) ∂P = d / 2 := by linarith
    have hpos_val : ∫ z, max 0 (z i - μ i) ∂P = d / 2 := by linarith
    have hm0 : ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 0), q w =
        d / (2 * (μ i - zl i)) := by
      rw [hmarg_int 0]
      have hae0 : (fun z : Fin n → ℝ => kWeight μ zl zu i (z i) 0) =ᵐ[P]
          fun z => max 0 (μ i - z i) / (μ i - zl i) := by
        filter_upwards [hae_supp] with z hz
        unfold kWeight
        rw [if_pos hlt]
        have hs' : max (zl i) (min (zu i) (z i)) = z i := by
          rw [min_eq_right (hz.2 i), max_eq_right (hz.1 i)]
        simp only [hs', Matrix.cons_val_zero]
        by_cases h0 : z i ≤ μ i
        · rw [max_eq_right (div_nonneg (by linarith) (by linarith)),
            max_eq_right (by linarith : 0 ≤ μ i - z i)]
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
            max_eq_left (by linarith : μ i - z i ≤ 0), zero_div]
      rw [integral_congr_ae hae0, integral_div, hneg_val, div_div, mul_comm]
    have hm2 : ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 2), q w =
        d / (2 * (zu i - μ i)) := by
      rw [hmarg_int 2]
      have hae2 : (fun z : Fin n → ℝ => kWeight μ zl zu i (z i) 2) =ᵐ[P]
          fun z => max 0 (z i - μ i) / (zu i - μ i) := by
        filter_upwards [hae_supp] with z hz
        unfold kWeight
        rw [if_pos hlt]
        have hs' : max (zl i) (min (zu i) (z i)) = z i := by
          rw [min_eq_right (hz.2 i), max_eq_right (hz.1 i)]
        simp only [hs']
        rw [(vec3_eval _ _ _).2.2]
        by_cases h0 : z i ≤ μ i
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
            max_eq_left (by linarith : z i - μ i ≤ 0), zero_div]
        · rw [max_eq_right (div_nonneg (by linarith) (by linarith)),
            max_eq_right (by linarith : 0 ≤ z i - μ i)]
      rw [integral_congr_ae hae2, integral_div, hpos_val, div_div, mul_comm]
    have hm1 : ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1), q w =
        1 - d * (zu i - zl i) / (2 * (zu i - μ i) * (μ i - zl i)) := by
      have htot : ∑ j : Fin 3, ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = j), q w = 1 := by
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), hq_sum]
      rw [Fin.sum_univ_three, hm0, hm2] at htot
      have hne1 : μ i - zl i ≠ 0 := by linarith
      have hne2 : zu i - μ i ≠ 0 := by linarith
      have hcalc : d / (2 * (μ i - zl i)) + d / (2 * (zu i - μ i)) =
          d * (zu i - zl i) / (2 * (zu i - μ i) * (μ i - zl i)) := by
        field_simp; ring
      linarith
    exact ⟨d, hd_nn, hd_le_hat, fun _ => ⟨hm0, hm1, hm2⟩, fun h => False.elim (h hlt)⟩
  · refine ⟨0, le_rfl, ?_, fun h => False.elim (hlt h), fun _ j => ?_⟩
    · obtain ⟨h1, h2⟩ := eq_of_not_lt hsc hlt
      unfold deltaHat
      exact le_min (hsc.delta_nonneg i) (by simp [h1, h2])
    · rw [hmarg_int j]
      unfold kWeight levelMass
      simp [hlt]

/-! ### Part 5: Pushing MAD from `d i` up to `deltaHat i` coordinate by coordinate -/

private noncomputable def pushCoord {n : ℕ} (μ δ zl zu : Fin n → ℝ) (i : Fin n)
    (q : (Fin n → Fin 3) → ℝ) : (Fin n → Fin 3) → ℝ :=
  if zl i < zu i then
    let cur1 := ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1), q w
    let tgt1 := levelMass (μ i) (δ i) (zl i) (zu i) 1
    let lam := if cur1 = 0 then 0 else (cur1 - tgt1) / cur1
    let α := (zu i - μ i) / (zu i - zl i)
    let β := (μ i - zl i) / (zu i - zl i)
    fun w =>
      if w i = 0 then q w + lam * α * q (Function.update w i 1)
      else if w i = 1 then (1 - lam) * q w
      else q w + lam * β * q (Function.update w i 1)
  else q

private lemma pushCoord_props {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ) {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥)
    (i : Fin n) (q : (Fin n → Fin 3) → ℝ)
    (hq_nn : ∀ w, 0 ≤ q w) (hq_sum : ∑ w, q w = 1)
    (hd : ∃ d : ℝ, 0 ≤ d ∧ d ≤ deltaHat (μ i) (δ i) (zl i) (zu i) ∧
      (zl i < zu i →
        ∑ w ∈ Finset.univ.filter (fun w => w i = 0), q w = d / (2 * (μ i - zl i)) ∧
        ∑ w ∈ Finset.univ.filter (fun w => w i = 1), q w =
          1 - d * (zu i - zl i) / (2 * (zu i - μ i) * (μ i - zl i)) ∧
        ∑ w ∈ Finset.univ.filter (fun w => w i = 2), q w = d / (2 * (zu i - μ i))) ∧
      (¬ zl i < zu i → ∀ j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
        levelMass (μ i) (δ i) (zl i) (zu i) j)) :
    let q' := pushCoord μ δ zl zu i q
    (∀ w, 0 ≤ q' w) ∧ ∑ w, q' w = 1 ∧
    (∀ j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q' w =
      levelMass (μ i) (δ i) (zl i) (zu i) j) ∧
    (∀ i' ≠ i, ∀ j, ∑ w ∈ Finset.univ.filter (fun w => w i' = j), q' w =
      ∑ w ∈ Finset.univ.filter (fun w => w i' = j), q w) ∧
    ∑ w, (q w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w) ≤
      ∑ w, (q' w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w) := by
  intro q'
  rcases hd with ⟨d, hd_nn, hd_le, hd_lt, hd_eq⟩
  by_cases hlt : zl i < zu i
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    obtain ⟨hm0, hm1, hm2⟩ := hd_lt hlt
    set cur1 := ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1), q w
    set tgt1 := levelMass (μ i) (δ i) (zl i) (zu i) 1
    set lam := if cur1 = 0 then 0 else (cur1 - tgt1) / cur1
    set α := (zu i - μ i) / (zu i - zl i)
    set β := (μ i - zl i) / (zu i - zl i)
    have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
    have hβ_pos : 0 < β := div_pos (by linarith) (by linarith)
    have hαβ : α + β = 1 := by
      dsimp [α, β]
      have hne : zu i - zl i ≠ 0 := by linarith
      field_simp
      ring
    have htgt1_nn : 0 ≤ tgt1 := levelMass_nonneg hsc i 1
    have htgt1_eq : tgt1 = 1 - deltaHat (μ i) (δ i) (zl i) (zu i) * (zu i - zl i) /
        (2 * (zu i - μ i) * (μ i - zl i)) := by
      dsimp [tgt1, levelMass]; rw [if_pos hlt]; rfl
    have htgt1_le : tgt1 ≤ cur1 := by
      rw [htgt1_eq, hm1]
      have hden : 0 < 2 * (zu i - μ i) * (μ i - zl i) := by positivity
      have hnum : d * (zu i - zl i) ≤ deltaHat (μ i) (δ i) (zl i) (zu i) * (zu i - zl i) :=
        mul_le_mul_of_nonneg_right hd_le (by linarith)
      have := div_le_div_of_nonneg_right hnum (le_of_lt hden)
      linarith
    have hcur1_nn : 0 ≤ cur1 := le_trans htgt1_nn htgt1_le
    have hlam0 : 0 ≤ lam := by
      dsimp [lam]; split_ifs with h0
      · exact le_rfl
      · exact div_nonneg (by linarith) hcur1_nn
    have hlam1 : lam ≤ 1 := by
      dsimp [lam]; split_ifs with h0
      · norm_num
      · exact (div_le_one (lt_of_le_of_ne hcur1_nn (Ne.symm h0))).mpr (by linarith)
    have hlam_cur1 : lam * cur1 = cur1 - tgt1 := by
      dsimp [lam]; split_ifs with h0
      · have : tgt1 = 0 := le_antisymm (h0 ▸ htgt1_le) htgt1_nn
        rw [h0, this]; ring
      · exact div_mul_cancel₀ _ h0
    have hq'_def : ∀ w, q' w =
        if w i = 0 then q w + lam * α * q (Function.update w i 1)
        else if w i = 1 then (1 - lam) * q w
        else q w + lam * β * q (Function.update w i 1) := by
      intro w; dsimp [q', pushCoord]; rw [if_pos hlt]
    -- Bijection between {w | w i = 0}, {w | w i = 1}, {w | w i = 2}
    have hbij : ∀ (j : Fin 3) (f : (Fin n → Fin 3) → ℝ),
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = j),
          f (Function.update w i 1) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1), f w := by
      intro j f
      apply Finset.sum_bij (fun w _ => Function.update w i 1)
      · intro w _; simp
      · intro w1 hw1 w2 hw2 heq
        funext k
        by_cases hk : k = i
        · subst hk; rw [(Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2]
        · have := congr_fun heq k
          simpa [Function.update_of_ne hk] using this
      · intro w hw
        refine ⟨Function.update w i j, by simp, ?_⟩
        funext k
        by_cases hk : k = i
        · subst hk; simp [(Finset.mem_filter.mp hw).2]
        · simp [Function.update_of_ne hk]
      · intro _ _; rfl
    have hq'_nn : ∀ w, 0 ≤ q' w := by
      intro w; rw [hq'_def w]
      split_ifs
      · exact add_nonneg (hq_nn w) (mul_nonneg (mul_nonneg hlam0 (le_of_lt hα_pos)) (hq_nn _))
      · exact mul_nonneg (by linarith) (hq_nn w)
      · exact add_nonneg (hq_nn w) (mul_nonneg (mul_nonneg hlam0 (le_of_lt hβ_pos)) (hq_nn _))
    have hmarg_i : ∀ j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q' w =
        levelMass (μ i) (δ i) (zl i) (zu i) j := by
      intro j
      fin_cases j
      · dsimp only [Fin.zero_eta, Fin.isValue]
        have hsimp : ∀ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 0),
            q' w = q w + lam * α * q (Function.update w i 1) := by
          intro w hw; rw [hq'_def w, if_pos (Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hsimp, Finset.sum_add_distrib, ← Finset.mul_sum,
          hbij 0 q, show ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1), q w = cur1 from rfl,
          mul_assoc, mul_comm α cur1, ← mul_assoc, hlam_cur1, hm0, hm1, htgt1_eq]
        dsimp [levelMass, α]; rw [if_pos hlt]; dsimp
        have h1 : μ i - zl i ≠ 0 := by linarith
        have h2 : zu i - μ i ≠ 0 := by linarith
        have h3 : zu i - zl i ≠ 0 := by linarith
        field_simp; ring
      · dsimp only [Fin.mk_one, Fin.isValue]
        have hsimp : ∀ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            q' w = (1 - lam) * q w := by
          intro w hw
          have hw1 : w i = 1 := (Finset.mem_filter.mp hw).2
          rw [hq'_def w, if_neg (by rw [hw1]; decide), if_pos hw1]
        rw [Finset.sum_congr rfl hsimp, ← Finset.mul_sum]
        change (1 - lam) * cur1 = tgt1
        linarith [hlam_cur1]
      · dsimp only [Fin.reduceFinMk, Fin.isValue]
        have hsimp : ∀ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 2),
            q' w = q w + lam * β * q (Function.update w i 1) := by
          intro w hw
          have hw2 : w i = 2 := (Finset.mem_filter.mp hw).2
          rw [hq'_def w, if_neg (by rw [hw2]; decide), if_neg (by rw [hw2]; decide)]
        rw [Finset.sum_congr rfl hsimp, Finset.sum_add_distrib, ← Finset.mul_sum,
          hbij 2 q, show ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1), q w = cur1 from rfl,
          mul_assoc, mul_comm β cur1, ← mul_assoc, hlam_cur1, hm2, hm1, htgt1_eq]
        dsimp [levelMass, β]; rw [if_pos hlt]; dsimp
        have h1 : μ i - zl i ≠ 0 := by linarith
        have h2 : zu i - μ i ≠ 0 := by linarith
        have h3 : zu i - zl i ≠ 0 := by linarith
        field_simp; ring
    have hq'_sum : ∑ w, q' w = 1 := by
      have htot := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin 3))) (g := fun w : Fin n → Fin 3 => w i)
        (fun _ _ => Finset.mem_univ _) (f := q')
      rw [← htot]
      simp_rw [hmarg_i]
      exact levelMass_sum hsc i
    have hmarg_other : ∀ i' ≠ i, ∀ j,
        ∑ w ∈ Finset.univ.filter (fun w => w i' = j), q' w =
          ∑ w ∈ Finset.univ.filter (fun w => w i' = j), q w := by
      intro i' hne j
      let S := Finset.univ.filter (fun w : Fin n → Fin 3 => w i' = j)
      have hsplit : ∀ φ : (Fin n → Fin 3) → ℝ,
          ∑ w ∈ S, φ w =
            ∑ w ∈ S.filter (fun w => w i = 0), φ w +
            ∑ w ∈ S.filter (fun w => w i = 1), φ w +
            ∑ w ∈ S.filter (fun w => w i = 2), φ w := by
        intro φ
        have := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin 3)))
          (g := fun w => w i) (fun _ _ => Finset.mem_univ _) (f := φ)
        rw [← this, Fin.sum_univ_three]
      have hbijS : ∀ (k : Fin 3),
          ∑ w ∈ S.filter (fun w => w i = k), q (Function.update w i 1) =
            ∑ w ∈ S.filter (fun w => w i = 1), q w := by
        intro k
        apply Finset.sum_bij (fun w _ => Function.update w i 1)
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hw ⊢
          exact ⟨by rw [Function.update_of_ne hne]; exact hw.1, by simp⟩
        · intro w1 hw1 w2 hw2 heq
          funext r
          by_cases hr : r = i
          · subst hr; rw [(Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2]
          · have := congr_fun heq r; simpa [Function.update_of_ne hr] using this
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hw
          refine ⟨Function.update w i k, ?_, ?_⟩
          · simp [S, Function.update_of_ne hne, hw.1]
          · funext r; by_cases hr : r = i
            · subst hr; simp [hw.2]
            · simp [Function.update_of_ne hr]
        · intro _ _; rfl
      rw [hsplit q', hsplit q]
      have s0 : ∑ w ∈ S.filter (fun w => w i = 0), q' w =
          ∑ w ∈ S.filter (fun w => w i = 0), q w +
            lam * α * ∑ w ∈ S.filter (fun w => w i = 1), q w := by
        have h1 : ∀ w ∈ S.filter (fun w => w i = 0),
            q' w = q w + lam * α * q (Function.update w i 1) := fun w hw => by
          rw [hq'_def w, if_pos (Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, hbijS 0]
      have s1 : ∑ w ∈ S.filter (fun w => w i = 1), q' w =
          (1 - lam) * ∑ w ∈ S.filter (fun w => w i = 1), q w := by
        have h1 : ∀ w ∈ S.filter (fun w => w i = 1), q' w = (1 - lam) * q w := fun w hw => by
          have hw1 := (Finset.mem_filter.mp hw).2
          rw [hq'_def w, if_neg (by rw [hw1]; decide), if_pos hw1]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have s2 : ∑ w ∈ S.filter (fun w => w i = 2), q' w =
          ∑ w ∈ S.filter (fun w => w i = 2), q w +
            lam * β * ∑ w ∈ S.filter (fun w => w i = 1), q w := by
        have h1 : ∀ w ∈ S.filter (fun w => w i = 2),
            q' w = q w + lam * β * q (Function.update w i 1) := fun w hw => by
          have hw2 := (Finset.mem_filter.mp hw).2
          rw [hq'_def w, if_neg (by rw [hw2]; decide), if_neg (by rw [hw2]; decide)]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, hbijS 2]
      rw [s0, s1, s2]
      have : lam * α + (1 - lam) + lam * β = 1 := by linear_combination lam * hαβ
      linear_combination (∑ w ∈ S.filter (fun w => w i = 1), q w) * this
    have hexp_ge :
        ∑ w, (q w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w) ≤
          ∑ w, (q' w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w) := by
      set g := secondStageCost W U V v0 b x
      have hsplit : ∀ φ : (Fin n → Fin 3) → EReal,
          ∑ w : Fin n → Fin 3, φ w =
            ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 0), φ w +
            ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1), φ w +
            ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 2), φ w := by
        intro φ
        have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := (Finset.univ : Finset (Fin 3))) (g := fun w : Fin n → Fin 3 => w i)
          (fun _ _ => Finset.mem_univ _) (f := φ)
        rw [← this, Fin.sum_univ_three]
      rw [hsplit (fun w => (q w : EReal) * g (gridPoint μ zl zu w)),
        hsplit (fun w => (q' w : EReal) * g (gridPoint μ zl zu w))]
      -- Rewrite the 0 and 2 sums of q'
      have hs0 : ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 0),
            (q' w : EReal) * g (gridPoint μ zl zu w) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 0),
            (q w : EReal) * g (gridPoint μ zl zu w) +
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            ((lam * α * q w : ℝ) : EReal) * g (gridPoint μ zl zu (Function.update w i 0)) := by
        have h1 : ∀ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 0),
            (q' w : EReal) * g (gridPoint μ zl zu w) =
              (q w : EReal) * g (gridPoint μ zl zu w) +
              ((lam * α * q (Function.update w i 1) : ℝ) : EReal) * g (gridPoint μ zl zu w) := by
          intro w hw
          rw [hq'_def w, if_pos (Finset.mem_filter.mp hw).2,
            ereal_add_mul_of_nonneg (hq_nn w)
              (mul_nonneg (mul_nonneg hlam0 (le_of_lt hα_pos)) (hq_nn _)) (hbot _)]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_bij (fun w _ => Function.update w i 1)
        · intro w _; simp
        · intro w1 hw1 w2 hw2 heq
          funext k; by_cases hk : k = i
          · subst hk; rw [(Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2]
          · have := congr_fun heq k; simpa [Function.update_of_ne hk] using this
        · intro w hw
          refine ⟨Function.update w i 0, by simp, ?_⟩
          funext k; by_cases hk : k = i
          · subst hk; simp [(Finset.mem_filter.mp hw).2]
          · simp [Function.update_of_ne hk]
        · intro w hw
          have heq : Function.update (Function.update w i 1) i 0 = w := by
            funext k; by_cases hk : k = i
            · subst hk; simp [(Finset.mem_filter.mp hw).2]
            · simp [Function.update_of_ne hk]
          rw [heq]
      have hs2 : ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 2),
            (q' w : EReal) * g (gridPoint μ zl zu w) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 2),
            (q w : EReal) * g (gridPoint μ zl zu w) +
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            ((lam * β * q w : ℝ) : EReal) * g (gridPoint μ zl zu (Function.update w i 2)) := by
        have h1 : ∀ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 2),
            (q' w : EReal) * g (gridPoint μ zl zu w) =
              (q w : EReal) * g (gridPoint μ zl zu w) +
              ((lam * β * q (Function.update w i 1) : ℝ) : EReal) * g (gridPoint μ zl zu w) := by
          intro w hw
          have hw2 := (Finset.mem_filter.mp hw).2
          rw [hq'_def w, if_neg (by rw [hw2]; decide), if_neg (by rw [hw2]; decide),
            ereal_add_mul_of_nonneg (hq_nn w)
              (mul_nonneg (mul_nonneg hlam0 (le_of_lt hβ_pos)) (hq_nn _)) (hbot _)]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_bij (fun w _ => Function.update w i 1)
        · intro w _; simp
        · intro w1 hw1 w2 hw2 heq
          funext k; by_cases hk : k = i
          · subst hk; rw [(Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2]
          · have := congr_fun heq k; simpa [Function.update_of_ne hk] using this
        · intro w hw
          refine ⟨Function.update w i 2, by simp, ?_⟩
          funext k; by_cases hk : k = i
          · subst hk; simp [(Finset.mem_filter.mp hw).2]
          · simp [Function.update_of_ne hk]
        · intro w hw
          have heq : Function.update (Function.update w i 1) i 2 = w := by
            funext k; by_cases hk : k = i
            · subst hk; simp [(Finset.mem_filter.mp hw).2]
            · simp [Function.update_of_ne hk]
          rw [heq]
      have hs1 : ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            (q' w : EReal) * g (gridPoint μ zl zu w) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            (((1 - lam) * q w : ℝ) : EReal) * g (gridPoint μ zl zu w) := by
        apply Finset.sum_congr rfl
        intro w hw
        have hw1 := (Finset.mem_filter.mp hw).2
        rw [hq'_def w, if_neg (by rw [hw1]; decide), if_pos hw1]
      rw [hs0, hs1, hs2]
      have hmid :
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            (q w : EReal) * g (gridPoint μ zl zu w) ≤
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            (((1 - lam) * q w : ℝ) : EReal) * g (gridPoint μ zl zu w) +
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            ((lam * α * q w : ℝ) : EReal) * g (gridPoint μ zl zu (Function.update w i 0)) +
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            ((lam * β * q w : ℝ) : EReal) * g (gridPoint μ zl zu (Function.update w i 2)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro w hw
        have hw1 : w i = 1 := (Finset.mem_filter.mp hw).2
        have hpt_comb :
            α • gridPoint μ zl zu (Function.update w i 0) +
              (1 - α) • gridPoint μ zl zu (Function.update w i 2) =
              gridPoint μ zl zu w := by
          ext k
          by_cases hk : k = i
          · subst hk
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gridPoint, Function.update_self,
              hw1, levelValue, α]
            have hv := vec3_eval (zl k) (μ k) (zu k)
            rw [hv.1, hv.2.1, hv.2.2]
            have hne : zu k - zl k ≠ 0 := by linarith
            field_simp; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gridPoint,
              Function.update_of_ne hk]
            ring
        have hconv_w : g (gridPoint μ zl zu w) ≤
            (α : EReal) * g (gridPoint μ zl zu (Function.update w i 0)) +
              (β : EReal) * g (gridPoint μ zl zu (Function.update w i 2)) := by
          have hβ_eq : β = 1 - α := by linarith
          rw [hβ_eq, ← hpt_comb]
          exact g_convex_combo W U V v0 b x hbot (le_of_lt hα_pos) (by linarith)
        have hmul_w := ereal_mul_le_mul_of_nonneg (mul_nonneg hlam0 (hq_nn w)) hconv_w
        rw [ereal_mul_add_of_nonneg (mul_nonneg hlam0 (hq_nn w))
          (ereal_mul_ne_bot_of_nonneg (le_of_lt hα_pos) (hbot _))
          (ereal_mul_ne_bot_of_nonneg (le_of_lt hβ_pos) (hbot _))] at hmul_w
        have hq_split : (q w : EReal) * g (gridPoint μ zl zu w) =
            (((1 - lam) * q w : ℝ) : EReal) * g (gridPoint μ zl zu w) +
              ((lam * q w : ℝ) : EReal) * g (gridPoint μ zl zu w) := by
          rw [← ereal_add_mul_of_nonneg (mul_nonneg (by linarith) (hq_nn w))
            (mul_nonneg hlam0 (hq_nn w)) (hbot _)]
          congr 2; ring
        rw [hq_split]
        have hrew1 : ((lam * q w : ℝ) : EReal) *
              ((α : EReal) * g (gridPoint μ zl zu (Function.update w i 0))) =
            ((lam * α * q w : ℝ) : EReal) * g (gridPoint μ zl zu (Function.update w i 0)) := by
          rw [← mul_assoc, ← EReal.coe_mul]; congr 2; ring
        have hrew2 : ((lam * q w : ℝ) : EReal) *
              ((β : EReal) * g (gridPoint μ zl zu (Function.update w i 2))) =
            ((lam * β * q w : ℝ) : EReal) * g (gridPoint μ zl zu (Function.update w i 2)) := by
          rw [← mul_assoc, ← EReal.coe_mul]; congr 2; ring
        rw [hrew1, hrew2] at hmul_w
        rw [add_assoc]
        exact add_le_add_right hmul_w _
      set A0 := ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 0),
        (q w : EReal) * g (gridPoint μ zl zu w)
      set A2 := ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 2),
        (q w : EReal) * g (gridPoint μ zl zu w)
      set B0 := ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
        ((lam * α * q w : ℝ) : EReal) * g (gridPoint μ zl zu (Function.update w i 0))
      set B1 := ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
        (((1 - lam) * q w : ℝ) : EReal) * g (gridPoint μ zl zu w)
      set B2 := ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
        ((lam * β * q w : ℝ) : EReal) * g (gridPoint μ zl zu (Function.update w i 2))
      have h1 : A0 + (∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = 1),
            (q w : EReal) * g (gridPoint μ zl zu w)) + A2 ≤
          A0 + (B1 + B0 + B2) + A2 :=
        add_le_add_left (add_le_add_right hmid A0) A2
      have heq_rhs : A0 + (B1 + B0 + B2) + A2 = A0 + B0 + B1 + (A2 + B2) := by
        calc A0 + (B1 + B0 + B2) + A2
            = A0 + (B0 + B1 + B2) + A2 := by rw [add_comm B1 B0]
          _ = (A0 + B0 + B1) + (B2 + A2) := by simp only [add_assoc]
          _ = A0 + B0 + B1 + (A2 + B2) := by rw [add_comm B2 A2]
      rw [← heq_rhs]
      exact h1
    exact ⟨hq'_nn, hq'_sum, hmarg_i, hmarg_other, hexp_ge⟩
  · have hq'_eq : q' = q := by dsimp [q', pushCoord]; rw [if_neg hlt]
    rw [hq'_eq]
    exact ⟨hq_nn, hq_sum, hd_eq hlt, fun _ _ _ => rfl, le_rfl⟩

private lemma reduce_to_target_grid {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ) {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥)
    {P : Measure (Fin n → ℝ)} (hP : P ∈ scenarioSet μ δ zl zu) :
    ∃ q : (Fin n → Fin 3) → ℝ,
      (∀ w, 0 ≤ q w) ∧ ∑ w, q w = 1 ∧
      (∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
        levelMass (μ i) (δ i) (zl i) (zu i) j) ∧
      DupacovaWets.Consistency.expect P (secondStageCost W U V v0 b x) ≤
        DupacovaWets.Consistency.expect (gridMeasure μ zl zu q) (secondStageCost W U V v0 b x) := by
  have hs1 := balayage_step1 W U V v0 b x hsc hbot hP
  dsimp only at hs1
  rcases hs1 with ⟨hq0_nn, hq0_sum, hq0_exp, hq0_d⟩
  let q0 : (Fin n → Fin 3) → ℝ := fun w => ∫ z, prodWeight μ zl zu w z ∂P
  -- Inductively push coordinates 0, ..., k - 1
  have hind : ∀ k ≤ n, ∃ q : (Fin n → Fin 3) → ℝ,
      (∀ w, 0 ≤ q w) ∧ ∑ w, q w = 1 ∧
      (∀ i : Fin n, i.1 < k → ∀ j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
        levelMass (μ i) (δ i) (zl i) (zu i) j) ∧
      (∀ i : Fin n, k ≤ i.1 → ∀ j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
        ∑ w ∈ Finset.univ.filter (fun w => w i = j), q0 w) ∧
      ∑ w, (q0 w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w) ≤
        ∑ w, (q w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨q0, hq0_nn, hq0_sum, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
        fun _ _ _ => rfl, le_rfl⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      obtain ⟨q, hq_nn, hq_sum, hq_done, hq_rem, hq_exp⟩ := ih (Nat.le_of_lt hk_lt)
      let idx : Fin n := ⟨k, hk_lt⟩
      have hd_idx : ∃ d : ℝ, 0 ≤ d ∧ d ≤ deltaHat (μ idx) (δ idx) (zl idx) (zu idx) ∧
          (zl idx < zu idx →
            ∑ w ∈ Finset.univ.filter (fun w => w idx = 0), q w = d / (2 * (μ idx - zl idx)) ∧
            ∑ w ∈ Finset.univ.filter (fun w => w idx = 1), q w =
              1 - d * (zu idx - zl idx) / (2 * (zu idx - μ idx) * (μ idx - zl idx)) ∧
            ∑ w ∈ Finset.univ.filter (fun w => w idx = 2), q w = d / (2 * (zu idx - μ idx))) ∧
          (¬ zl idx < zu idx → ∀ j, ∑ w ∈ Finset.univ.filter (fun w => w idx = j), q w =
            levelMass (μ idx) (δ idx) (zl idx) (zu idx) j) := by
        simpa only [hq_rem idx le_rfl] using hq0_d idx
      obtain ⟨hq'_nn, hq'_sum, hq'_idx, hq'_other, hq'_exp⟩ :=
        pushCoord_props W U V v0 b x hsc hbot idx q hq_nn hq_sum hd_idx
      refine ⟨pushCoord μ δ zl zu idx q, hq'_nn, hq'_sum, ?_, ?_, le_trans hq_exp hq'_exp⟩
      · intro i hi j
        by_cases hki : i = idx
        · subst hki; exact hq'_idx j
        · rw [hq'_other i hki j]
          have hlt' : i.1 < k := by
            have hne : i.1 ≠ k := fun h => hki (Fin.ext h)
            omega
          exact hq_done i hlt' j
      · intro i hi j
        have hne : i ≠ idx := fun h => by have := congr_arg Fin.val h; dsimp [idx] at this; omega
        rw [hq'_other i hne j, hq_rem i (Nat.le_of_succ_le hi) j]
  obtain ⟨q, hq_nn, hq_sum, hq_marg, _, hq_exp⟩ := hind n le_rfl
  refine ⟨q, hq_nn, hq_sum, fun i j => hq_marg i i.2 j, ?_⟩
  rw [gridMeasure_expect μ zl zu q hq_nn _ hbot]
  rw [gridMeasure_expect μ zl zu q0 hq0_nn _ hbot] at hq0_exp
  exact le_trans hq0_exp hq_exp

/-! ### Part 6: Attainment on the compact grid polytope -/

private lemma sum_prod_levelMass_marginals {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) (j : Fin 3) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 => w i = j),
      ∏ k : Fin n, levelMass (μ k) (δ k) (zl k) (zu k) (w k) =
      levelMass (μ i) (δ i) (zl i) (zu i) j := by
  let p' : Fin n → Fin 3 → ℝ :=
    fun k l => if k = i then (if l = j then levelMass (μ i) (δ i) (zl i) (zu i) j else 0)
      else levelMass (μ k) (δ k) (zl k) (zu k) l
  have h1 : ∀ w : Fin n → Fin 3,
      (if w i = j then ∏ k, levelMass (μ k) (δ k) (zl k) (zu k) (w k) else 0) =
        ∏ k, p' k (w k) := by
    intro w
    by_cases hw : w i = j
    · rw [if_pos hw]
      apply Finset.prod_congr rfl
      intro k _
      dsimp [p']
      split_ifs with hk hl
      · subst hk; rw [hw]
      · subst hk; exact False.elim (hl hw)
      · rfl
    · rw [if_neg hw]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [p', hw]
  rw [Finset.sum_filter]
  simp_rw [h1]
  rw [← Fintype.prod_sum p']
  have h2 : ∀ k : Fin n, ∑ l : Fin 3, p' k l =
      if k = i then levelMass (μ i) (δ i) (zl i) (zu i) j else 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [p']
    · simp [p', hk, levelMass_sum hsc k]
  simp_rw [h2]
  simp

end SupermodDROProp1

theorem solution {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ) (U : Matrix (Fin r) (Fin m) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ) (b : Fin m → ℝ) (μ δ zl zu : Fin n → ℝ)
    (hsc : ScenarioAssumptions μ δ zl zu) (x : Fin l → ℝ)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥) :
    ∃ P ∈ scenarioSet μ δ zl zu,
      DupacovaWets.Consistency.expect P (secondStageCost W U V v0 b x) =
        scenarioWorstCase (secondStageCost W U V v0 b x) μ δ zl zu ∧
      ∀ i, (zl i < zu i →
          (P {z | z i = zl i}).toReal = deltaHat (μ i) (δ i) (zl i) (zu i) / (2 * (μ i - zl i)) ∧
          (P {z | z i = μ i}).toReal = 1 - deltaHat (μ i) (δ i) (zl i) (zu i) * (zu i - zl i) /
            (2 * (zu i - μ i) * (μ i - zl i)) ∧
          (P {z | z i = zu i}).toReal = deltaHat (μ i) (δ i) (zl i) (zu i) / (2 * (zu i - μ i)) ∧
          P {z | z i ≠ zl i ∧ z i ≠ μ i ∧ z i ≠ zu i} = 0) ∧
        (zl i = zu i → P {z | z i = μ i} = 1) := by
  open SupermodDROProp1 in
  let G := Fin n → Fin 3
  let Qset : Set (G → ℝ) :=
    {q | (∀ w, 0 ≤ q w) ∧ ∑ w, q w = 1 ∧
      ∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
        levelMass (μ i) (δ i) (zl i) (zu i) j}
  let q_prod : G → ℝ := fun w => ∏ i : Fin n, levelMass (μ i) (δ i) (zl i) (zu i) (w i)
  have hq_prod_mem : q_prod ∈ Qset := by
    refine ⟨fun w => Finset.prod_nonneg fun i _ => levelMass_nonneg hsc i (w i), ?_, ?_⟩
    · dsimp [q_prod]
      rw [← Fintype.prod_sum (fun i j => levelMass (μ i) (δ i) (zl i) (zu i) j)]
      simp [levelMass_sum hsc]
    · intro i j
      exact sum_prod_levelMass_marginals hsc i j
  by_cases htop : ∃ w : G, (∀ i, 0 < levelMass (μ i) (δ i) (zl i) (zu i) (w i)) ∧
      secondStageCost W U V v0 b x (gridPoint μ zl zu w) = ⊤
  · rcases htop with ⟨w0, hw0_pos, hw0_top⟩
    have hP_mem := gridMeasure_mem_scenarioSet hsc q_prod hq_prod_mem.1 hq_prod_mem.2.1 hq_prod_mem.2.2
    have hexp_top : DupacovaWets.Consistency.expect (gridMeasure μ zl zu q_prod)
        (secondStageCost W U V v0 b x) = ⊤ := by
      rw [gridMeasure_expect μ zl zu q_prod hq_prod_mem.1 _ hbot]
      have hqp0 : 0 < q_prod w0 := Finset.prod_pos fun i _ => hw0_pos i
      have hne : ∀ w ∈ (Finset.univ : Finset G),
          (q_prod w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w) ≠ ⊥ :=
        fun w _ => ereal_mul_ne_bot_of_nonneg (hq_prod_mem.1 w) (hbot _)
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun w => (q_prod w : EReal) * secondStageCost W U V v0 b x (gridPoint μ zl zu w))
        (Finset.mem_univ w0)
      rw [← hsplit, hw0_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hqp0),
        EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ (fun w hw => hne w (Finset.mem_of_mem_erase hw)))]
    refine ⟨gridMeasure μ zl zu q_prod, hP_mem, ?_,
      gridMeasure_marginals hsc q_prod hq_prod_mem.1 hq_prod_mem.2.1 hq_prod_mem.2.2⟩
    apply le_antisymm
    · exact le_iSup₂_of_le (gridMeasure μ zl zu q_prod) hP_mem le_rfl
    · rw [hexp_top]; exact le_top
  · push Not at htop
    have hQ_closed : IsClosed Qset := by
      have h1 : IsClosed {q : G → ℝ | ∀ w, 0 ≤ q w} := by
        simpa [Set.ofPred_forall] using
          isClosed_iInter fun w : G => isClosed_le continuous_const (continuous_apply w)
      have h2 : IsClosed {q : G → ℝ | ∑ w, q w = 1} :=
        isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const
      have h3 : IsClosed {q : G → ℝ | ∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), q w =
          levelMass (μ i) (δ i) (zl i) (zu i) j} := by
        simpa [Set.ofPred_forall] using
          isClosed_iInter fun i => isClosed_iInter fun j =>
            isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const
      exact h1.inter (h2.inter h3)
    have hQ_sub : Qset ⊆ Set.pi Set.univ (fun _ : G => Set.Icc (0 : ℝ) 1) := by
      intro q hq w _
      refine ⟨hq.1 w, ?_⟩
      rw [← hq.2.1]
      exact Finset.single_le_sum (fun u _ => hq.1 u) (Finset.mem_univ w)
    have hQ_compact : IsCompact Qset :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hQ_closed hQ_sub
    let c : G → ℝ := fun w =>
      (secondStageCost W U V v0 b x (gridPoint μ zl zu w)).toReal
    let L : (G → ℝ) → ℝ := fun q => ∑ w, q w * c w
    have hL_cont : Continuous L :=
      continuous_finsetSum _ fun w _ => (continuous_apply w).mul continuous_const
    obtain ⟨qstar, hqstar_mem, hqstar_max⟩ :=
      hQ_compact.exists_isMaxOn ⟨q_prod, hq_prod_mem⟩ hL_cont.continuousOn
    have hexp_eq_L : ∀ q ∈ Qset,
        DupacovaWets.Consistency.expect (gridMeasure μ zl zu q) (secondStageCost W U V v0 b x) =
          ((L q : ℝ) : EReal) := by
      intro q hq
      rw [gridMeasure_expect μ zl zu q hq.1 _ hbot]
      dsimp [L]
      rw [ereal_coe_sum]
      apply Finset.sum_congr rfl
      intro w _
      rcases eq_or_lt_of_le (hq.1 w) with hq0 | hqp
      · rw [← hq0]; simp
      · have hall_pos : ∀ i, 0 < levelMass (μ i) (δ i) (zl i) (zu i) (w i) := by
          intro i
          rw [← hq.2.2 i (w i)]
          exact lt_of_lt_of_le hqp
            (Finset.single_le_sum (fun u _ => hq.1 u) (by simp))
        rw [EReal.coe_mul]
        congr 1
        exact (EReal.coe_toReal (htop w hall_pos) (hbot _)).symm
    have hP_mem :=
      gridMeasure_mem_scenarioSet hsc qstar hqstar_mem.1 hqstar_mem.2.1 hqstar_mem.2.2
    refine ⟨gridMeasure μ zl zu qstar, hP_mem, ?_,
      gridMeasure_marginals hsc qstar hqstar_mem.1 hqstar_mem.2.1 hqstar_mem.2.2⟩
    apply le_antisymm
    · exact le_iSup₂_of_le (gridMeasure μ zl zu qstar) hP_mem le_rfl
    · unfold scenarioWorstCase
      refine iSup₂_le fun P hP => ?_
      obtain ⟨q, hq_nn, hq_sum, hq_marg, hle⟩ :=
        reduce_to_target_grid W U V v0 b x hsc hbot hP
      have hq_mem : q ∈ Qset := ⟨hq_nn, hq_sum, hq_marg⟩
      calc DupacovaWets.Consistency.expect P (secondStageCost W U V v0 b x)
          ≤ DupacovaWets.Consistency.expect (gridMeasure μ zl zu q)
              (secondStageCost W U V v0 b x) := hle
        _ = ((L q : ℝ) : EReal) := hexp_eq_L q hq_mem
        _ ≤ ((L qstar : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (hqstar_max hq_mem)
        _ = DupacovaWets.Consistency.expect (gridMeasure μ zl zu qstar)
              (secondStageCost W U V v0 b x) := (hexp_eq_L qstar hqstar_mem).symm
