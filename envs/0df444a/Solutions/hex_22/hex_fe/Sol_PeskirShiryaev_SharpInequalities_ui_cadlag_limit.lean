-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.ui_cadlag_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:19:48.900717+00:00
-- url     : https://prove2.me/submissions/dbc829a6-0305-45d4-bc23-7ca97f2e1443

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
import Mathlib.Probability.Martingale.Convergence
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ULAux

lemma grid_eq (j l m : ℕ) (h : l ≤ m) :
    ((j * 2 ^ (m - l) : ℕ) : ℝ≥0) / 2 ^ m = (j : ℝ≥0) / 2 ^ l := by
  have h2 : (2 : ℝ≥0) ^ m = 2 ^ (m - l) * 2 ^ l := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [h2]; push_cast
  rw [mul_comm ((2 : ℝ≥0) ^ (m - l)) (2 ^ l), mul_div_mul_right _ _ (by positivity)]

lemma nat_le_of_div_le {p q m : ℕ} (h : (p : ℝ≥0) / 2 ^ m ≤ (q : ℝ≥0) / 2 ^ m) : p ≤ q := by
  have : (p : ℝ≥0) ≤ q := by
    rwa [div_le_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast this

lemma nat_lt_of_div_lt {p q m : ℕ} (h : (p : ℝ≥0) / 2 ^ m < (q : ℝ≥0) / 2 ^ m) : p < q := by
  have : (p : ℝ≥0) < q := by
    rwa [div_lt_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast this

lemma dyadic_approx (g : ℝ≥0 → ℝ) (t : ℝ≥0) (hg : ContinuousWithinAt g (Set.Ici t) t)
    (U : Set ℝ) (hU : IsOpen U) (ht : g t ∈ U) :
    ∃ l j : ℕ, t ≤ (j : ℝ≥0) / 2 ^ l ∧ g ((j : ℝ≥0) / 2 ^ l) ∈ U := by
  set d : ℕ → ℝ≥0 := fun l => (⌈t * 2 ^ l⌉₊ : ℝ≥0) / 2 ^ l with hd
  have hlo : ∀ l, t ≤ d l := fun l => by
    simp only [hd]
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hhi : ∀ l, d l ≤ t + (1 / 2) ^ l := fun l => by
    simp only [hd]
    rw [div_le_iff₀ (by positivity)]
    have := Nat.ceil_lt_add_one (by positivity : (0:ℝ≥0) ≤ t * 2 ^ l)
    have e : (t + (1 / 2) ^ l) * 2 ^ l = t * 2 ^ l + 1 := by
      rw [add_mul, ← mul_pow]; norm_num
    rw [e]; exact this.le
  have hlim : Tendsto d atTop (𝓝[Set.Ici t] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlo⟩
    have h0 : Tendsto (fun l : ℕ => t + (1 / 2 : ℝ≥0) ^ l) atTop (𝓝 t) := by
      have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0))
        (by norm_num)).const_add t
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hlo hhi
  have := (hg.tendsto.comp hlim).eventually (hU.mem_nhds ht)
  obtain ⟨l, hl⟩ := this.exists
  exact ⟨l, _, hlo l, hl⟩

lemma osc_upcrossings {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hg : ∀ t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t) {a b : ℝ} (hab : a < b)
    (hA : ∀ T : ℝ≥0, ∃ t ≥ T, X t ω < a) (hB : ∀ T : ℝ≥0, ∃ t ≥ T, b < X t ω) :
    ∀ K : ℕ, ∃ m₀ R : ℕ, ∀ m ≥ m₀,
      K ≤ upcrossingsBefore a b (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (R * 2 ^ m) ω := by
  intro K
  induction K with
  | zero => exact ⟨0, 0, fun _ _ => Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨m₀, R, hR⟩ := ih
    obtain ⟨t0, ht0, ht0a⟩ := hA (R : ℝ≥0)
    obtain ⟨l0, j0, hj0, hj0a⟩ := dyadic_approx (fun s => X s ω) t0 (hg t0) (Set.Iio a)
      isOpen_Iio ht0a
    obtain ⟨t1, ht1, ht1b⟩ := hB ((j0 : ℝ≥0) / 2 ^ l0)
    obtain ⟨l1, j1, hj1, hj1b⟩ := dyadic_approx (fun s => X s ω) t1 (hg t1) (Set.Ioi b)
      isOpen_Ioi ht1b
    refine ⟨max m₀ (max l0 l1), ⌈(j1 : ℝ≥0) / 2 ^ l1⌉₊ + 1, fun m hm => ?_⟩
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hl0 : l0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hl1 : l1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have e0 := grid_eq j0 l0 m hl0
    have e1 := grid_eq j1 l1 m hl1
    have hN1 : R * 2 ^ m ≤ j0 * 2 ^ (m - l0) := by
      apply nat_le_of_div_le (m := m)
      rw [e0]
      have : ((R * 2 ^ m : ℕ) : ℝ≥0) / 2 ^ m = R := by
        push_cast; rw [mul_div_assoc, div_self (by positivity), mul_one]
      rw [this]; exact ht0.trans hj0
    have hN12 : j0 * 2 ^ (m - l0) ≤ j1 * 2 ^ (m - l1) := by
      apply nat_le_of_div_le (m := m)
      rw [e0, e1]; exact ht1.trans hj1
    have hN2 : j1 * 2 ^ (m - l1) + 1 ≤ (⌈(j1 : ℝ≥0) / 2 ^ l1⌉₊ + 1) * 2 ^ m := by
      have : j1 * 2 ^ (m - l1) < (⌈(j1 : ℝ≥0) / 2 ^ l1⌉₊ + 1) * 2 ^ m := by
        apply nat_lt_of_div_lt (m := m)
        rw [e1]
        have : (((⌈(j1 : ℝ≥0) / 2 ^ l1⌉₊ + 1) * 2 ^ m : ℕ) : ℝ≥0) / 2 ^ m
            = (⌈(j1 : ℝ≥0) / 2 ^ l1⌉₊ : ℝ≥0) + 1 := by
          push_cast; rw [mul_div_assoc, div_self (by positivity), mul_one]
        rw [this]
        exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
      omega
    have hlt := upcrossingsBefore_lt_of_exists_upcrossing
      (f := fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (ω := ω) hab hN1
      (by show X _ ω < a; rw [e0]; exact hj0a) hN12 (by show b < X _ ω; rw [e1]; exact hj1b)
    have hmono : upcrossingsBefore a b (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω)
        (j1 * 2 ^ (m - l1) + 1) ω ≤ upcrossingsBefore a b (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω)
        ((⌈(j1 : ℝ≥0) / 2 ^ l1⌉₊ + 1) * 2 ^ m) ω :=
      upcrossingsBefore_mono (f := fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) hab hN2 ω
    have := hR m hm0
    omega

noncomputable def gridFilt {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (m : ℕ) :
    Filtration ℕ mΩ where
  seq k := ℱ ((k : ℝ≥0) / 2 ^ m)
  mono' i j hij := ℱ.mono (by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hij)
  le' k := ℱ.le _

noncomputable def intFilt {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) :
    Filtration ℕ mΩ where
  seq k := ℱ (k : ℝ≥0)
  mono' i j hij := ℱ.mono (by exact_mod_cast hij)
  le' k := ℱ.le _

lemma grid_sub {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X ℱ P) (m : ℕ) :
    Submartingale (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (gridFilt ℱ m) P :=
  ⟨fun k => hX.1 _, fun i j hij => hX.2.1 _ _ (by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hij), fun k => hX.2.2 _⟩

lemma int_sub {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X ℱ P) :
    Submartingale (fun (k : ℕ) ω => X (k : ℝ≥0) ω) (intFilt ℱ) P :=
  ⟨fun k => hX.1 _, fun i j hij => hX.2.1 _ _ (by exact_mod_cast hij), fun k => hX.2.2 _⟩

lemma integral_abs_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) {C : ℝ≥0} (hC : eLpNorm f 1 P ≤ C) :
    ∫ ω, |f ω| ∂P ≤ C := by
  have := integral_norm_eq_lintegral_enorm hf
  simp only [Real.norm_eq_abs] at this
  rw [this]
  apply ENNReal.toReal_le_coe_of_le_coe
  rwa [← eLpNorm_one_eq_lintegral_enorm]

lemma upcross_lintegral_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X ℱ P) {C : ℝ≥0} (hC : ∀ t, eLpNorm (X t) 1 P ≤ C) {a b : ℝ}
    (hab : a < b) (m : ℕ) :
    ∫⁻ ω, (upcrossingsBefore a b (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (m * 2 ^ m) ω
      : ℝ≥0∞) ∂P ≤ ENNReal.ofReal ((C + |a|) / (b - a)) := by
  set f : ℕ → Ω → ℝ := fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω with hfdef
  have hs := grid_sub hX m
  have hint := hs.1.integrable_upcrossingsBefore (μ := P) (N := m * 2 ^ m) hab
  have hdoob := hs.mul_integral_upcrossingsBefore_le_integral_pos_part a b (m * 2 ^ m)
  have hpos : ∫ ω, (f (m * 2 ^ m) ω - a)⁺ ∂P ≤ C + |a| := by
    have hXi := hs.2.2 (m * 2 ^ m)
    calc ∫ ω, (f (m * 2 ^ m) ω - a)⁺ ∂P ≤ ∫ ω, (|f (m * 2 ^ m) ω| + |a|) ∂P := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall fun ω => posPart_nonneg _
          · exact hXi.abs.add (integrable_const _)
          · refine Eventually.of_forall fun ω => ?_
            dsimp only
            have h1 := le_abs_self (f (m * 2 ^ m) ω)
            have h2 := neg_abs_le a
            rw [posPart_def]
            exact max_le (by linarith) (by positivity)
      _ = ∫ ω, |f (m * 2 ^ m) ω| ∂P + |a| := by
          rw [integral_add hXi.abs (integrable_const _)]; congr 1; simp
      _ ≤ C + |a| := by
          gcongr
          exact integral_abs_le hXi.aestronglyMeasurable (hC _)
  have hle : ∫ ω, (upcrossingsBefore a b f (m * 2 ^ m) ω : ℝ) ∂P ≤ (C + |a|) / (b - a) := by
    rw [le_div_iff₀ (by linarith), mul_comm]
    exact hdoob.trans hpos
  calc ∫⁻ ω, (upcrossingsBefore a b f (m * 2 ^ m) ω : ℝ≥0∞) ∂P
      = ∫⁻ ω, ENNReal.ofReal (upcrossingsBefore a b f (m * 2 ^ m) ω : ℝ) ∂P := by
        congr 1; funext ω; rw [ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (∫ ω, (upcrossingsBefore a b f (m * 2 ^ m) ω : ℝ) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun ω => Nat.cast_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle

lemma ae_liminf_finite {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X ℱ P) {C : ℝ≥0} (hC : ∀ t, eLpNorm (X t) 1 P ≤ C) {a b : ℝ}
    (hab : a < b) :
    ∀ᵐ ω ∂P, liminf (fun m : ℕ => (upcrossingsBefore a b
      (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (m * 2 ^ m) ω : ℝ≥0∞)) atTop < ∞ := by
  have hmeas : ∀ m : ℕ, Measurable (fun ω => (upcrossingsBefore a b
      (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (m * 2 ^ m) ω : ℝ≥0∞)) := fun m =>
    measurable_from_top.comp ((grid_sub hX m).1.measurable_upcrossingsBefore hab)
  have hfat := lintegral_liminf_le (μ := P) (u := atTop) hmeas
  have hbd : liminf (fun m : ℕ => ∫⁻ ω, (upcrossingsBefore a b
      (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (m * 2 ^ m) ω : ℝ≥0∞) ∂P) atTop
      ≤ ENNReal.ofReal ((C + |a|) / (b - a)) := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
    exact upcross_lintegral_bound P hX hC hab m
  have hfin : ∫⁻ ω, liminf (fun m : ℕ => (upcrossingsBefore a b
      (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (m * 2 ^ m) ω : ℝ≥0∞)) atTop ∂P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfat.trans hbd)
  exact ae_lt_top (Measurable.liminf hmeas) hfin

lemma no_osc {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hg : ∀ t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t) {a b : ℝ} (hab : a < b)
    (hfin : liminf (fun m : ℕ => (upcrossingsBefore a b
      (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (m * 2 ^ m) ω : ℝ≥0∞)) atTop < ∞)
    (hA : ∀ T : ℝ≥0, ∃ t ≥ T, X t ω < a) (hB : ∀ T : ℝ≥0, ∃ t ≥ T, b < X t ω) : False := by
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hfin.ne
  obtain ⟨m₀, R, hR⟩ := osc_upcrossings X ω hg hab hA hB K
  have : (K : ℝ≥0∞) ≤ liminf (fun m : ℕ => (upcrossingsBefore a b
      (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (m * 2 ^ m) ω : ℝ≥0∞)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    rw [eventually_atTop]
    refine ⟨max m₀ R, fun m hm => ?_⟩
    have h1 := hR m (le_trans (le_max_left _ _) hm)
    have h2 : R * 2 ^ m ≤ m * 2 ^ m :=
      Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) hm)
    have h3 := upcrossingsBefore_mono (f := fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) hab h2 ω
    exact_mod_cast h1.trans h3
  exact absurd (lt_of_le_of_lt this hK) (lt_irrefl _)

end ULAux

open ULAux in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (hX : PeskirShiryaev.SharpInequalities.IsUICadlagSubmartingale P ℱ X x) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ Integrable Y P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (Y ω))) ∧
      ∀ t, X t ≤ᵐ[P] P[Y | ℱ t] := by
  obtain ⟨hsub, hui, hpath⟩ := hX
  obtain ⟨C, hC⟩ := hui.2.2
  set Z : ℕ → Ω → ℝ := fun (k : ℕ) ω => X (k : ℝ≥0) ω with hZ
  have hZs : Submartingale Z (intFilt ℱ) P := int_sub hsub
  have hZui : UniformIntegrable Z 1 P :=
    ⟨fun n => hui.1 _, fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := hui.2.1 hε
      exact ⟨δ, hδ, fun i => h _⟩, ⟨C, fun n => hC _⟩⟩
  set Y := (intFilt ℱ).limitProcess Z P with hYdef
  have hYm : Measurable Y :=
    (Filtration.stronglyMeasurable_limit_process' (ℱ := intFilt ℱ) (f := Z) (μ := P)).measurable
  have hYi : Integrable Y P :=
    (memLp_one_iff_integrable).1 (hZs.memLp_limitProcess (fun n => hC _))
  have hae := hZs.ae_tendsto_limitProcess (fun n => hC _)
  have hL1 := hZs.tendsto_eLpNorm_one_limitProcess hZui
  refine ⟨Y, hYm, hYi, ?_, ?_⟩
  ·
    have hall : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ, q.1 < q.2 →
        liminf (fun m : ℕ => (upcrossingsBefore (q.1 : ℝ) (q.2 : ℝ)
          (fun (k : ℕ) ω => X ((k : ℝ≥0) / 2 ^ m) ω) (m * 2 ^ m) ω : ℝ≥0∞)) atTop < ∞ := by
      rw [ae_all_iff]
      intro q
      by_cases hq : q.1 < q.2
      · filter_upwards [ae_liminf_finite P hsub hC (a := (q.1 : ℝ)) (b := (q.2 : ℝ))
          (by exact_mod_cast hq)] with ω hω _ using hω
      · exact Eventually.of_forall fun ω h => absurd h hq
    filter_upwards [hall, hae, hpath] with ω hω hZω hpω
    have hrc := hpω.2.2.1
    have hZω' : Tendsto (fun n : ℕ => X (n : ℝ≥0) ω) atTop (𝓝 (Y ω)) := hZω
    rw [tendsto_order]
    constructor
    · intro a' ha'
      rw [eventually_atTop]
      by_contra hcon
      push Not at hcon
      obtain ⟨q2, hq2a, hq2y⟩ := exists_rat_btwn ha'
      obtain ⟨q1, hq1a, hq1y⟩ := exists_rat_btwn hq2a

      have hev := (tendsto_order.1 hZω').1 _ hq2y
      rw [eventually_atTop] at hev
      obtain ⟨N0, hN0⟩ := hev
      refine no_osc X ω hrc (a := q1) (b := q2) (by exact_mod_cast hq1y)
        (hω (q1, q2) (by exact_mod_cast hq1y)) ?_ ?_
      · intro T
        obtain ⟨t, ht, hta⟩ := hcon T
        exact ⟨t, ht, lt_of_le_of_lt hta hq1a⟩
      · intro T
        refine ⟨((max N0 ⌈T⌉₊ : ℕ) : ℝ≥0), ?_, hN0 _ (le_max_left _ _)⟩
        exact (Nat.le_ceil T).trans (by exact_mod_cast le_max_right _ _)
    · intro b' hb'
      rw [eventually_atTop]
      by_contra hcon
      push Not at hcon
      obtain ⟨q1, hq1y, hq1b⟩ := exists_rat_btwn hb'
      obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn hq1b
      have hev := (tendsto_order.1 hZω').2 _ hq1y
      rw [eventually_atTop] at hev
      obtain ⟨N0, hN0⟩ := hev
      refine no_osc X ω hrc (a := q1) (b := q2) (by exact_mod_cast hq2a)
        (hω (q1, q2) (by exact_mod_cast hq2a)) ?_ ?_
      · intro T
        refine ⟨((max N0 ⌈T⌉₊ : ℕ) : ℝ≥0), ?_, hN0 _ (le_max_left _ _)⟩
        exact (Nat.le_ceil T).trans (by exact_mod_cast le_max_right _ _)
      · intro T
        obtain ⟨t, ht, htb⟩ := hcon T
        exact ⟨t, ht, lt_of_lt_of_le hq2b htb⟩
  ·
    intro t
    have hint : ∀ s, Integrable (X s) P := hsub.2.2
    suffices h : X t ≤ᵐ[P.trim (ℱ.le t)] P[Y | ℱ t] from ae_le_of_ae_le_trim h
    refine ae_le_of_forall_setIntegral_le ((hint t).trim _ (hsub.1 t))
      (integrable_condExp.trim _ stronglyMeasurable_condExp) fun s hs _ => ?_
    rw [← setIntegral_trim _ (hsub.1 t) hs, ← setIntegral_trim _ stronglyMeasurable_condExp hs,
      setIntegral_condExp (ℱ.le t) hYi hs]
    have hlim : Tendsto (fun n => ∫ ω in s, Z n ω ∂P) atTop (𝓝 (∫ ω in s, Y ω ∂P)) :=
      tendsto_setIntegral_of_L1' Y hYi.aestronglyMeasurable
        (Eventually.of_forall fun n => hint _) hL1 s
    refine ge_of_tendsto hlim ?_
    rw [eventually_atTop]
    refine ⟨⌈t⌉₊, fun n hn => ?_⟩
    exact hsub.setIntegral_le ((Nat.le_ceil t).trans (by exact_mod_cast hn)) hs
