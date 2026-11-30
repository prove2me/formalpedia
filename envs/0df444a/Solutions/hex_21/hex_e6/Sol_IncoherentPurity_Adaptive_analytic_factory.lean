-- Prove2me | solution 1 for IncoherentPurity.Adaptive.analytic_factory
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:42.428929+00:00
-- url     : https://prove2.me/submissions/3e0d61bb-8323-4d93-ad42-b3091ba10fe4

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_c9.hex_57.Thm_IncoherentPurity_Adaptive_np_double_factory
import Theorems.hex_b4.hex_43.Thm_IncoherentPurity_Adaptive_np_factory_mul
import Theorems.hex_e4.hex_33.Thm_IncoherentPurity_Adaptive_np_factory_comp
import Theorems.hex_81.hex_36.Thm_IncoherentPurity_Adaptive_np_factory_power_series
import Theorems.hex_f7.hex_fb.Thm_IncoherentPurity_Adaptive_np_conformal_reduction

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace AuxNP

/-- `f` can be simulated on `S` by one factory with uniformly bounded expected cost. -/
def Sim (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
    factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
    factoryCost F p ≤ ENNReal.ofReal C

lemma Sim.mono {S T : Set ℝ} {f : ℝ → ℝ} (h : Sim T f) (hST : S ⊆ T) : Sim S f := by
  obtain ⟨F, C, hF⟩ := h
  exact ⟨F, C, fun p hp => hF p (hST hp)⟩

lemma Sim.congr {S : Set ℝ} {f g : ℝ → ℝ} (h : Sim S f) (hfg : ∀ p ∈ S, f p = g p) : Sim S g := by
  obtain ⟨F, C, hF⟩ := h
  exact ⟨F, C, fun p hp => by rw [← hfg p hp]; exact hF p hp⟩

instance coinLaw_finite (p : ℝ) : IsFiniteMeasure (coinLaw p) := ⟨by simp [coinLaw]⟩

instance msc_sum : MeasurableSingletonClass (Unit ⊕ Bool) :=
  ⟨fun x => by
    rw [measurableSet_sum_iff]
    exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩

lemma measurableSet_stopsAt (F : CoinFactory) (n : ℕ) (b : Bool) :
    MeasurableSet {h : F.Seed × (Fin n → Bool) | stopsAt F n b h} := by
  unfold stopsAt
  refine MeasurableSet.inter ?_ ?_
  · exact F.measurable_decision n (measurableSet_singleton _)
  · have : MeasurableSet (⋂ j, ⋂ (hj : j < n), {h : F.Seed × (Fin n → Bool) |
          F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}) := by
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
      have hm : Measurable fun h : F.Seed × (Fin n → Bool) =>
          (h.1, fun i : Fin j => h.2 ⟨i, lt_trans i.isLt hj⟩) :=
        measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
          (measurable_pi_apply _).comp measurable_snd)
      exact (F.measurable_decision j).comp hm (measurableSet_singleton _)
    have e : (⋂ j, ⋂ (hj : j < n), {h : F.Seed × (Fin n → Bool) |
          F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}) =
        {h | ∀ j (hj : j < n), F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩)
          = Sum.inl ()} := by
      ext h; simp [Set.mem_iInter]
    rw [e] at this
    exact this

/-! ### Proposition 13 (constants) -/

abbrev constFactory (c : ℝ) : CoinFactory where
  Seed := ℝ
  seedMS := inferInstance
  seedLaw := volume.restrict (Set.Ico (0:ℝ) 1)
  seed_probability := ⟨by simp⟩
  decision _ h := if h.1 < c then Sum.inr true else Sum.inr false
  measurable_decision n := by
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const

lemma const_stops (c : ℝ) (n : ℕ) (b : Bool) (h : ℝ × (Fin n → Bool)) :
    stopsAt (constFactory c) n b h ↔ n = 0 ∧ (b = decide (h.1 < c)) := by
  unfold stopsAt
  cases n with
  | zero =>
    simp only [constFactory, true_and, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    split_ifs with h1 <;> simp [h1]
  | succ m =>
    simp only [Nat.add_one_ne_zero, false_and, iff_false, not_and]
    intro _ hall
    have := hall 0 (by omega)
    revert this
    split_ifs <;> simp


lemma const_stopMass_succ (c p : ℝ) (m : ℕ) (b : Bool) :
    stopMass (constFactory c) p (m+1) b = 0 := by
  unfold stopMass
  convert measure_empty (μ := ((constFactory c).seedLaw.prod
    (Measure.pi fun _ : Fin (m+1) => coinLaw p)))
  ext h
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rw [const_stops]; omega

lemma const_stopMass_zero (c p : ℝ) (b : Bool) :
    stopMass (constFactory c) p 0 b =
      volume ({u : ℝ | b = decide (u < c)} ∩ Set.Ico 0 1) := by
  unfold stopMass
  have : {h : (constFactory c).Seed × (Fin 0 → Bool) | stopsAt (constFactory c) 0 b h} =
      ({u : ℝ | b = decide (u < c)}) ×ˢ Set.univ := by
    ext h; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    rw [const_stops]; simp
  rw [this, Measure.prod_prod]
  have hm : MeasurableSet {u : ℝ | b = decide (u < c)} := by
    cases b
    · simp only [Bool.false_eq, decide_eq_false_iff_not, not_lt]; exact measurableSet_Ici
    · simp only [Bool.true_eq, decide_eq_true_eq]; exact measurableSet_Iio
  simp only [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact Measure.restrict_apply hm

/-- **NP Proposition 13** (constants; with auxiliary randomness no flips are needed). -/
theorem sim_const (S : Set ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Sim S (fun _ => c) := by
  refine ⟨constFactory c, 0, fun p _ => ?_⟩
  have hT : stopMass (constFactory c) p 0 true = ENNReal.ofReal c := by
    rw [const_stopMass_zero]
    have : {u : ℝ | true = decide (u < c)} ∩ Set.Ico 0 1 = Set.Ico 0 c := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico, Bool.true_eq,
        decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, h2, by linarith⟩
    rw [this, Real.volume_Ico, sub_zero]
  have hF : stopMass (constFactory c) p 0 false = ENNReal.ofReal (1 - c) := by
    rw [const_stopMass_zero]
    have : {u : ℝ | false = decide (u < c)} ∩ Set.Ico 0 1 = Set.Ico c 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico, Bool.false_eq,
        decide_eq_false_iff_not, not_lt]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [this, Real.volume_Ico]
  refine ⟨?_, ?_, ?_⟩
  · unfold factoryTerminates
    rw [tsum_eq_single 0]
    · rw [hT, hF, ← ENNReal.ofReal_add (by linarith) hc0]; simp
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [const_stopMass_succ]
  · unfold factoryTrue
    rw [tsum_eq_single 0, hT]
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [const_stopMass_succ]
  · unfold factoryCost
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [const_stopMass_succ]


/-! ### Complement `1 - f` (swap the output) -/

abbrev complFactory (F : CoinFactory) : CoinFactory :=
  { F with
    decision := fun n h => Sum.map id (fun b => !b) (F.decision n h)
    measurable_decision := fun n =>
      (measurable_of_countable (Sum.map id (fun b : Bool => !b))).comp (F.measurable_decision n) }

lemma compl_stops (F : CoinFactory) (n : ℕ) (b : Bool) (h : F.Seed × (Fin n → Bool)) :
    stopsAt (complFactory F) n b h ↔ stopsAt F n (!b) h := by
  unfold stopsAt
  have e1 : ∀ (d : Unit ⊕ Bool), Sum.map id (fun b => !b) d = Sum.inl () ↔ d = Sum.inl () := by
    intro d; cases d <;> simp
  have e2 : ∀ (d : Unit ⊕ Bool), Sum.map id (fun b => !b) d = Sum.inr b ↔ d = Sum.inr (!b) := by
    intro d; cases d <;> simp [Bool.not_eq_eq_eq_not]
  simp only [e1, e2]

lemma compl_stopMass (F : CoinFactory) (p : ℝ) (n : ℕ) (b : Bool) :
    stopMass (complFactory F) p n b = stopMass F p n (!b) := by
  unfold stopMass
  congr 1
  ext h
  exact compl_stops F n b h

theorem sim_compl {S : Set ℝ} {f : ℝ → ℝ} (h : Sim S f) (hf0 : ∀ p ∈ S, 0 ≤ f p) :
    Sim S (fun p => 1 - f p) := by
  obtain ⟨F, C, hF⟩ := h
  refine ⟨complFactory F, C, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF p hp
  unfold factoryTerminates factoryTrue factoryCost at *
  simp only [compl_stopMass, Bool.not_false, Bool.not_true]
  refine ⟨by simpa only [add_comm] using h1, ?_, by simpa only [add_comm] using h3⟩
  rw [ENNReal.tsum_add, h2] at h1
  rw [ENNReal.ofReal_sub _ (hf0 p hp), ENNReal.ofReal_one]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1

/-! ### Reflection `f (1 - p)` (swap heads and tails of the input coin) -/

abbrev reflFactory (F : CoinFactory) : CoinFactory :=
  { F with
    decision := fun n h => F.decision n (h.1, fun i => !(h.2 i))
    measurable_decision := fun n =>
      (F.measurable_decision n).comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        (measurable_of_countable (fun b : Bool => !b)).comp
          ((measurable_pi_apply i).comp measurable_snd))) }

lemma pi_coin_map_not (p : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => coinLaw p).map (fun x i => !(x i)) =
      Measure.pi fun _ : Fin n => coinLaw (1 - p) := by
  have hm : Measurable (fun (x : Fin n → Bool) (i : Fin n) => !(x i)) :=
    measurable_of_countable _
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x)]
  have : (fun (x : Fin n → Bool) (i : Fin n) => !(x i)) ⁻¹' {x} = {fun i => !(x i)} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  rw [this, Measure.pi_singleton, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp [coinLaw]

lemma refl_stopMass (F : CoinFactory) (p : ℝ) (n : ℕ) (b : Bool) :
    stopMass (reflFactory F) p n b = stopMass F (1 - p) n b := by
  have : IsProbabilityMeasure F.seedLaw := F.seed_probability
  unfold stopMass
  have hm : Measurable (Prod.map (id : F.Seed → F.Seed) (fun (x : Fin n → Bool) i => !(x i))) :=
    measurable_id.prodMap (measurable_of_countable _)
  have hE := measurableSet_stopsAt F n b
  rw [← pi_coin_map_not p, ← Measure.map_id (μ := F.seedLaw),
    Measure.map_prod_map _ _ measurable_id (measurable_of_countable _),
    Measure.map_apply hm hE, Measure.map_id]
  rfl

theorem sim_refl {S T : Set ℝ} {f : ℝ → ℝ} (h : Sim T f)
    (hST : ∀ p ∈ S, 1 - p ∈ T) : Sim S (fun p => f (1 - p)) := by
  obtain ⟨F, C, hF⟩ := h
  refine ⟨reflFactory F, C, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF (1 - p) (hST p hp)
  unfold factoryTerminates factoryTrue factoryCost at *
  simp only [refl_stopMass F p]
  exact ⟨h1, h2, h3⟩


/-! ### Mixtures `λ f + (1-λ) g` (choose a factory with an auxiliary `λ`-coin) -/

abbrev mixFactory (lam : ℝ) (F G : CoinFactory) : CoinFactory where
  Seed := ℝ × F.Seed × G.Seed
  seedMS := inferInstance
  seedLaw := (volume.restrict (Set.Ico (0:ℝ) 1)).prod (F.seedLaw.prod G.seedLaw)
  seed_probability := by
    have := F.seed_probability; have := G.seed_probability
    have : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩
    infer_instance
  decision n h := if h.1.1 < lam then F.decision n (h.1.2.1, h.2) else G.decision n (h.1.2.2, h.2)
  measurable_decision n := by
    refine Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const)
      ((F.measurable_decision n).comp ?_) ((G.measurable_decision n).comp ?_)
    · exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    · exact (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd

lemma mix_stops (lam : ℝ) (F G : CoinFactory) (n : ℕ) (b : Bool)
    (h : (mixFactory lam F G).Seed × (Fin n → Bool)) :
    stopsAt (mixFactory lam F G) n b h ↔
      (h.1.1 < lam ∧ stopsAt F n b (h.1.2.1, h.2)) ∨
        (¬ h.1.1 < lam ∧ stopsAt G n b (h.1.2.2, h.2)) := by
  unfold stopsAt
  by_cases hl : h.1.1 < lam <;> simp [hl]

lemma mix_stopMass (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (F G : CoinFactory) (p : ℝ)
    (n : ℕ) (b : Bool) :
    stopMass (mixFactory lam F G) p n b =
      ENNReal.ofReal lam * stopMass F p n b + ENNReal.ofReal (1 - lam) * stopMass G p n b := by
  have := F.seed_probability; have := G.seed_probability
  set ν := Measure.pi fun _ : Fin n => coinLaw p
  have hA := measurableSet_stopsAt F n b
  have hB := measurableSet_stopsAt G n b
  have hE := measurableSet_stopsAt (mixFactory lam F G) n b
  unfold stopMass
  rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hA, Measure.prod_apply_symm hB,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hA),
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hB),
    ← lintegral_add_left ((measurable_measure_prodMk_right hA).const_mul _)]
  refine lintegral_congr fun x => ?_
  set A := (fun s => (s, x)) ⁻¹' {h : F.Seed × (Fin n → Bool) | stopsAt F n b h}
  set B := (fun s => (s, x)) ⁻¹' {h : G.Seed × (Fin n → Bool) | stopsAt G n b h}
  have hAm : MeasurableSet A := measurable_prodMk_right hA
  have hBm : MeasurableSet B := measurable_prodMk_right hB
  have hset : (fun s => (s, x)) ⁻¹' {h : (mixFactory lam F G).Seed × (Fin n → Bool) |
      stopsAt (mixFactory lam F G) n b h} =
      (Set.Iio lam ×ˢ (A ×ˢ Set.univ)) ∪ (Set.Ici lam ×ˢ (Set.univ ×ˢ B)) := by
    ext ⟨u, sf, sg⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_prod, Set.mem_Iio,
      Set.mem_Ici, Set.mem_univ, and_true, true_and, A, B]
    rw [mix_stops]
    simp only [not_lt]
  rw [hset, measure_union, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod]
  · simp only [measure_univ, mul_one, one_mul]
    rw [Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Ici]
    have e1 : Set.Iio lam ∩ Set.Ico 0 1 = Set.Ico 0 lam := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, h2, by linarith⟩
    have e2 : Set.Ici lam ∩ Set.Ico 0 1 = Set.Ico lam 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [e1, e2, Real.volume_Ico, Real.volume_Ico, sub_zero]
  · rw [Set.disjoint_left]
    rintro ⟨u, sf, sg⟩ h1 h2
    have a1 : u < lam := h1.1
    have a2 : lam ≤ u := h2.1
    linarith
  · exact measurableSet_Ici.prod (MeasurableSet.univ.prod hBm)

theorem sim_mix {S : Set ℝ} {f g : ℝ → ℝ} (hf : Sim S f) (hg : Sim S g)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) (hg0 : ∀ p ∈ S, 0 ≤ g p) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) : Sim S (fun p => lam * f p + (1 - lam) * g p) := by
  obtain ⟨F, CF, hF⟩ := hf
  obtain ⟨G, CG, hG⟩ := hg
  refine ⟨mixFactory lam F G, max CF CG, fun p hp => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hF p hp
  obtain ⟨g1, g2, g3⟩ := hG p hp
  unfold factoryTerminates factoryTrue factoryCost at *
  simp only [mix_stopMass lam hl0 hl1]
  have hsum : ENNReal.ofReal lam + ENNReal.ofReal (1 - lam) = 1 := by
    rw [← ENNReal.ofReal_add hl0 (by linarith)]; simp
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ n, ENNReal.ofReal lam * stopMass F p n false +
        ENNReal.ofReal (1 - lam) * stopMass G p n false +
        (ENNReal.ofReal lam * stopMass F p n true + ENNReal.ofReal (1 - lam) * stopMass G p n true)
        = ENNReal.ofReal lam * (stopMass F p n false + stopMass F p n true) +
          ENNReal.ofReal (1 - lam) * (stopMass G p n false + stopMass G p n true) := by
      intro n; ring
    simp_rw [this]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, f1, g1, mul_one, mul_one,
      hsum]
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, f2, g2,
      ← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg hl0 (hf0 p hp)) (mul_nonneg (by linarith) (hg0 p hp))]
  · have : ∀ n : ℕ, (n : ℝ≥0∞) * (ENNReal.ofReal lam * stopMass F p n false +
        ENNReal.ofReal (1 - lam) * stopMass G p n false +
        (ENNReal.ofReal lam * stopMass F p n true + ENNReal.ofReal (1 - lam) * stopMass G p n true))
        = ENNReal.ofReal lam * ((n : ℝ≥0∞) * (stopMass F p n false + stopMass F p n true)) +
          ENNReal.ofReal (1 - lam) * ((n : ℝ≥0∞) * (stopMass G p n false + stopMass G p n true)) := by
      intro n; ring
    simp_rw [this]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    calc ENNReal.ofReal lam * (∑' n : ℕ, (n : ℝ≥0∞) * (stopMass F p n false + stopMass F p n true))
          + ENNReal.ofReal (1 - lam) *
            (∑' n : ℕ, (n : ℝ≥0∞) * (stopMass G p n false + stopMass G p n true))
        ≤ ENNReal.ofReal lam * ENNReal.ofReal (max CF CG) +
          ENNReal.ofReal (1 - lam) * ENNReal.ofReal (max CF CG) := by
          gcongr
          · exact f3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          · exact g3.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      _ = ENNReal.ofReal (max CF CG) := by rw [← add_mul, hsum, one_mul]

/-! ## The Nacu–Peres child statements (bounded-expected-cost versions) -/

/-- NP Theorem 1 (p. 2 / p. 11): `2p` on `[0, 1/2 - 4ε]`. -/
def NP_Thm1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/8 → Sim (Set.Icc 0 (1/2 - 4*ε)) (fun p => 2 * p)

/-- NP Proposition 14(i) (p. 14): products. -/
def NP_Prop14_mul : Prop :=
  ∀ (S : Set ℝ) (f g : ℝ → ℝ), S ⊆ Set.Icc 0 1 → Sim S f → Sim S g →
    (∀ p ∈ S, 0 ≤ f p ∧ 0 ≤ g p) → Sim S (fun p => f p * g p)

/-- NP Proposition 14(ii) (p. 14): composition. -/
def NP_Prop14_comp : Prop :=
  ∀ (S T : Set ℝ) (f g : ℝ → ℝ), S ⊆ Set.Icc 0 1 → T ⊆ Set.Icc 0 1 → Sim T f → Sim S g →
    (∀ p ∈ S, g p ∈ T) → Sim S (fun p => f (g p))

/-- NP Proposition 14(iii) (p. 14): sums bounded away from 1. -/
def NP_Prop14_add : Prop :=
  ∀ (S : Set ℝ) (f g : ℝ → ℝ) (ε : ℝ), S ⊆ Set.Icc 0 1 → 0 < ε → Sim S f → Sim S g →
    (∀ p ∈ S, 0 ≤ f p ∧ 0 ≤ g p ∧ f p + g p < 1 - ε) → Sim S (fun p => f p + g p)

/-- NP Proposition 16 (p. 15): power series with nonnegative coefficients. -/
def NP_Prop16 : Prop :=
  ∀ (a : ℕ → ℝ) (t ε : ℝ), (∀ n, 0 ≤ a n) → 0 < t → t ≤ 1 → 0 < ε →
    Summable (fun n => a n * t ^ n) → ∑' n, a n * t ^ n < 1 →
    Sim (Set.Icc 0 (t - 2*ε)) (fun p => ∑' n, a n * p ^ n)

/-- NP Theorem 19 (p. 16-17), conformal step: after the Möbius-type change of variables
`φ = g₂ ∘ g₁ⁿ`, `f` becomes a power series converging on a neighbourhood of `φ([a,b])`. -/
def NP_Thm19_conformal : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), 0 < a → a ≤ b → b < 1 → (∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x) →
    ∃ (t c : ℝ) (n : ℕ) (d : ℕ → ℝ) (r : ℝ), 0 < t ∧ 0 < c ∧
      (∀ x ∈ Set.Icc a b, (x - a + t) * (b - a + 2*t) / (c * (b + t - x)) < 1) ∧
      (∀ x ∈ Set.Icc a b,
        (1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) /
          (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) < r) ∧
      0 < n ∧ Summable (fun k => |d k| * r ^ k) ∧
      ∀ x ∈ Set.Icc a b, HasSum (fun k => d k * ((1 - ((x - a + t) * (b - a + 2*t) /
          (c * (b + t - x))) ^ n) / (1 + ((x - a + t) * (b - a + 2*t) /
          (c * (b + t - x))) ^ n)) ^ k) (f x)

/-! ## Derived results -/

/-- **NP Proposition 14(iii)** (p. 14–15), proved from Theorem 1 and Proposition 14(ii) exactly
as in NP: `f + g = h ∘ ψ` with `h(p) = 2p` and `ψ = (f+g)/2` a fair mixture. -/
theorem np_prop14_add_proved (hT1 : NP_Thm1) (hComp : NP_Prop14_comp) : NP_Prop14_add := by
  intro S f g ε hS hε hf hg hfg
  have hψ := sim_mix hf hg (fun p hp => (hfg p hp).1) (fun p hp => (hfg p hp).2.1)
    (lam := 1/2) (by norm_num) (by norm_num)
  set ε0 := min ε (1/2) with hε0
  have hε00 : 0 < ε0 := lt_min hε (by norm_num)
  have hε0e : ε0 ≤ ε := min_le_left _ _
  have hε01 : ε0 ≤ 1/2 := min_le_right _ _
  have hT := hT1 (ε0/8) (by positivity) (by linarith)
  have := hComp S (Set.Icc 0 (1/2 - 4*(ε0/8))) (fun p => 2 * p) _ hS
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hT hψ (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hfg p hp
      exact ⟨by positivity, by linarith⟩)
  exact this.congr fun p _ => by ring

section Derived

variable (hT1 : NP_Thm1) (hMul : NP_Prop14_mul) (hComp : NP_Prop14_comp)
  (hAdd : NP_Prop14_add) (h16 : NP_Prop16)

include hMul in
lemma sim_const_mul {S : Set ℝ} {f : ℝ → ℝ} (hS : S ⊆ Set.Icc 0 1) (hf : Sim S f)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Sim S (fun p => c * f p) :=
  hMul S (fun _ => c) f hS (sim_const S c hc0 hc1) hf fun p hp => ⟨hc0, hf0 p hp⟩

include hT1 hComp in
lemma sim_pow2 {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ (n : ℕ) (q : ℝ → ℝ), Sim S q → (∀ p ∈ S, 0 ≤ q p ∧ 2 ^ n * q p ≤ 1 - ε) →
      Sim S (fun p => 2 ^ n * q p) := by
  intro n
  induction n with
  | zero => intro q hq _; exact hq.congr fun p _ => by ring
  | succ n ih =>
    intro q hq hb
    have h1 : Sim S (fun p => 2 ^ n * q p) := ih q hq fun p hp => by
      obtain ⟨h0, h2⟩ := hb p hp
      refine ⟨h0, ?_⟩
      have : (0:ℝ) ≤ 2 ^ n * q p := by positivity
      rw [pow_succ] at h2; nlinarith
    have hT : Sim (Set.Icc 0 (1/2 - 4*(ε/8))) (fun p => 2 * p) :=
      hT1 (ε/8) (by positivity) (by linarith)
    have := hComp S _ (fun p => 2 * p) (fun p => 2 ^ n * q p) hS
      (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hT h1 (fun p hp => by
        obtain ⟨h0, h2⟩ := hb p hp
        refine ⟨by positivity, ?_⟩
        rw [pow_succ] at h2; linarith)
    exact this.congr fun p _ => by ring

include hT1 hMul hComp in
/-- **NP Proposition 15** (p. 15): scaling by `a > 0` when `a f < 1 - ε`. -/
theorem sim_scale {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {f : ℝ → ℝ} (hf : Sim S f)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hb : ∀ p ∈ S, a * f p < 1 - ε) : Sim S (fun p => a * f p) := by
  set ε' := min ε (1/2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  have hq := sim_const_mul hMul hS hf hf0 (c := a / 2 ^ n) (by positivity)
    (by rw [div_le_one h2n]; exact hn.le)
  have := sim_pow2 hT1 hComp hS hε'0 hε'1 n _ hq (fun p hp => by
    refine ⟨mul_nonneg (by positivity) (hf0 p hp), ?_⟩
    have := hb p hp
    rw [← mul_assoc, mul_div_cancel₀ _ h2n.ne']
    linarith [min_le_left ε (1/2)])
  exact this.congr fun p _ => by field_simp

include hAdd in
/-- **NP Proposition 14(iv)** (p. 14): differences bounded away from 0. -/
theorem sim_sub {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {f g : ℝ → ℝ} (hf : Sim S f) (hg : Sim S g)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) (hf1 : ∀ p ∈ S, f p ≤ 1) (hg0 : ∀ p ∈ S, 0 ≤ g p) {ε : ℝ}
    (hε : 0 < ε) (hfg : ∀ p ∈ S, ε < f p - g p) : Sim S (fun p => f p - g p) := by
  have h1 := sim_compl hf hf0
  have h2 := hAdd S (fun p => 1 - f p) g ε hS hε h1 hg (fun p hp => by
    refine ⟨by linarith [hf1 p hp], hg0 p hp, by linarith [hfg p hp]⟩)
  have h3 := sim_compl h2 (fun p hp => by
    have := hf1 p hp; have := hg0 p hp; linarith)
  exact h3.congr fun p _ => by ring

lemma sim_empty (f : ℝ → ℝ) : Sim ∅ f := ⟨constFactory 0, 0, fun _ hp => absurd hp (by simp)⟩

include hT1 hMul hComp hAdd h16 in
/-- **NP Proposition 17** (p. 16): power series with arbitrary real coefficients, on a set
whose supremum is below the radius of convergence, with values in `(ε, 1-ε)`. -/
theorem sim_series {S : Set ℝ} (a : ℕ → ℝ) {s r ε : ℝ} (hS : S ⊆ Set.Icc 0 s) (hs1 : s < 1)
    (hsr : s < r) (hsum : Summable (fun n => |a n| * r ^ n)) (hε : 0 < ε)
    (hb : ∀ p ∈ S, ε < ∑' n, a n * p ^ n ∧ ∑' n, a n * p ^ n < 1 - ε) :
    Sim S (fun p => ∑' n, a n * p ^ n) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · exact sim_empty _
  have hs0 : 0 ≤ s := (hS hp0).1.trans (hS hp0).2
  set t := min r 1 with ht
  have hst : s < t := lt_min hsr hs1
  have ht0 : 0 < t := hs0.trans_lt hst
  have htr : t ≤ r := min_le_left _ _
  have ht1 : t ≤ 1 := min_le_right _ _
  have hS1 : S ⊆ Set.Icc 0 1 := fun p hp => ⟨(hS hp).1, (hS hp).2.trans (by linarith)⟩
  -- domination
  have hdom : ∀ p, 0 ≤ p → p ≤ r → ∀ n, |a n| * p ^ n ≤ |a n| * r ^ n := fun p hp hpr n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpr n) (abs_nonneg _)
  have hsumt : Summable (fun n => |a n| * t ^ n) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (hdom t ht0.le htr) hsum
  set M := ∑' n, |a n| * t ^ n with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun n => by positivity
  set K := 2 * M + 1 with hK
  have hK0 : 0 < K := by positivity
  set ap : ℕ → ℝ := fun n => max (a n) 0 / K
  set am : ℕ → ℝ := fun n => max (-a n) 0 / K
  have hap0 : ∀ n, 0 ≤ ap n := fun n => div_nonneg (le_max_right _ _) hK0.le
  have ham0 : ∀ n, 0 ≤ am n := fun n => div_nonneg (le_max_right _ _) hK0.le
  have hapl : ∀ n, ap n ≤ |a n| / K := fun n =>
    div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) hK0.le
  have haml : ∀ n, am n ≤ |a n| / K := fun n =>
    div_le_div_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) hK0.le
  have hsumK : ∀ p, 0 ≤ p → p ≤ r → Summable (fun n => |a n| / K * p ^ n) := fun p hp hpr =>
    (Summable.of_nonneg_of_le (fun n => by positivity) (hdom p hp hpr) hsum).div_const K
      |>.congr fun n => by ring
  have hsP : ∀ (c : ℕ → ℝ), (∀ n, 0 ≤ c n) → (∀ n, c n ≤ |a n| / K) → ∀ p, 0 ≤ p → p ≤ r →
      Summable (fun n => c n * p ^ n) := fun c hc0 hcl p hp hpr =>
    Summable.of_nonneg_of_le (fun n => by have := hc0 n; positivity)
      (fun n => mul_le_mul_of_nonneg_right (hcl n) (by positivity)) (hsumK p hp hpr)
  have hlt : ∀ (c : ℕ → ℝ), (∀ n, 0 ≤ c n) → (∀ n, c n ≤ |a n| / K) → ∀ p, 0 ≤ p → p ≤ t →
      ∑' n, c n * p ^ n < 1 := fun c hc0 hcl p hp hpt => by
    calc ∑' n, c n * p ^ n ≤ ∑' n, |a n| / K * t ^ n := by
          refine Summable.tsum_le_tsum (fun n => ?_) (hsP c hc0 hcl p hp (hpt.trans htr))
            (hsumK t ht0.le htr)
          exact mul_le_mul (hcl n) (pow_le_pow_left₀ hp hpt n) (by positivity)
            (div_nonneg (abs_nonneg _) hK0.le)
      _ = M / K := by rw [hM, ← tsum_div_const]; congr 1; funext n; ring
      _ < 1 := by rw [div_lt_one hK0]; linarith
  have hG := h16 ap t ((t - s)/2) hap0 ht0 ht1 (by linarith)
    (hsP ap hap0 hapl t ht0.le htr) (hlt ap hap0 hapl t ht0.le le_rfl)
  have hH := h16 am t ((t - s)/2) ham0 ht0 ht1 (by linarith)
    (hsP am ham0 haml t ht0.le htr) (hlt am ham0 haml t ht0.le le_rfl)
  rw [show t - 2 * ((t - s) / 2) = s by ring] at hG hH
  have hdiff : ∀ p ∈ S, (∑' n, ap n * p ^ n) - (∑' n, am n * p ^ n) =
      (∑' n, a n * p ^ n) / K := by
    intro p hp
    have hp0 := (hS hp).1
    have hpr : p ≤ r := (hS hp).2.trans hsr.le
    rw [← (hsP ap hap0 hapl p hp0 hpr).tsum_sub (hsP am ham0 haml p hp0 hpr), ← tsum_div_const]
    congr 1; funext n
    simp only [ap, am]
    rcases le_total 0 (a n) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hsub := sim_sub hAdd hS1 (hG.mono hS) (hH.mono hS)
    (fun p hp => tsum_nonneg fun n => mul_nonneg (hap0 n) (pow_nonneg (hS hp).1 n))
    (fun p hp => (hlt ap hap0 hapl p (hS hp).1 ((hS hp).2.trans hst.le)).le)
    (fun p hp => tsum_nonneg fun n => mul_nonneg (ham0 n) (pow_nonneg (hS hp).1 n))
    (ε := ε / K) (by positivity) (fun p hp => by
      rw [hdiff p hp]; exact div_lt_div_of_pos_right (hb p hp).1 hK0)
  have hsub' : Sim S (fun p => (∑' n, a n * p ^ n) / K) := hsub.congr hdiff
  have := sim_scale hT1 hMul hComp hS1 hsub'
    (fun p hp => div_nonneg (hε.le.trans (hb p hp).1.le) hK0.le) hK0 hε
    (fun p hp => by rw [mul_div_cancel₀ _ hK0.ne']; exact (hb p hp).2)
  exact this.congr fun p _ => by field_simp

include hT1 hMul hComp hAdd h16 in
/-- Linear functions with values in `(ε, 1-ε)` (special case of Proposition 17). -/
theorem sim_linear {S : Set ℝ} {s : ℝ} (hS : S ⊆ Set.Icc 0 s) (hs1 : s < 1) (α β : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hb : ∀ p ∈ S, ε < α * p + β ∧ α * p + β < 1 - ε) :
    Sim S (fun p => α * p + β) := by
  set a : ℕ → ℝ := fun n => if n = 0 then β else if n = 1 then α else 0
  have hfin : ∀ p : ℝ, ∀ n ∉ Finset.range 2, a n * p ^ n = 0 := by
    intro p n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [a, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hval : ∀ p : ℝ, ∑' n, a n * p ^ n = α * p + β := by
    intro p
    rw [tsum_eq_sum (hfin p)]
    simp [a, Finset.sum_range_succ]; ring
  have hsum : Summable (fun n => |a n| * 1 ^ n) := by
    refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    simp [a, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have := sim_series hT1 hMul hComp hAdd h16 a hS hs1 hs1 hsum hε
    (fun p hp => by rw [hval]; exact hb p hp)
  exact this.congr fun p _ => hval p

include hT1 hMul hComp h16 in
/-- **NP Proposition 18** (p. 16): quotients. -/
theorem sim_div {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {f g : ℝ → ℝ} (hf : Sim S f) (hg : Sim S g)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hg1 : ∀ p ∈ S, ε < g p ∧ g p ≤ 1) (hfg : ∀ p ∈ S, f p / g p < 1 - ε) :
    Sim S (fun p => f p / g p) := by
  set C := ε / 2 with hC
  set t := 1 - 5 * ε / 8 with ht
  have hgeo : ∀ q : ℝ, 0 ≤ q → q < 1 → HasSum (fun n => C * q ^ n) (C / (1 - q)) := by
    intro q hq0 hq1
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left C
    simpa [div_eq_mul_inv] using this
  have h16' := h16 (fun _ => C) t (3 * ε / 16) (fun _ => by positivity) (by linarith)
    (by linarith) (by positivity) (hgeo t (by linarith) (by linarith)).summable
    (by rw [(hgeo t (by linarith) (by linarith)).tsum_eq, ht, div_lt_one (by linarith)]; linarith)
  rw [show t - 2 * (3 * ε / 16) = 1 - ε by rw [ht]; ring] at h16'
  have hR := sim_refl h16' (S := Set.Icc ε 1) (fun p hp => ⟨by linarith [hp.2], by linarith [hp.1]⟩)
  have hψ := hComp S (Set.Icc ε 1) _ g hS (fun x hx => ⟨by linarith [hx.1], hx.2⟩) hR hg
    (fun p hp => ⟨(hg1 p hp).1.le, (hg1 p hp).2⟩)
  have hψv : ∀ p ∈ S, (∑' n, C * (1 - g p) ^ n) = C / g p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hg1 p hp
    rw [(hgeo (1 - g p) (by linarith) (by linarith)).tsum_eq]; congr 1; ring
  have hψ' : Sim S (fun p => C / g p) := hψ.congr hψv
  have hprod := hMul S f (fun p => C / g p) hS hf hψ' (fun p hp =>
    ⟨hf0 p hp, div_nonneg (by positivity) (hε.trans (hg1 p hp).1).le⟩)
  have := sim_scale hT1 hMul hComp hS hprod (fun p hp =>
      mul_nonneg (hf0 p hp) (div_nonneg (by positivity) (hε.trans (hg1 p hp).1).le))
    (a := 2 / ε) (by positivity) hε (fun p hp => by
      have := hfg p hp
      have hg0 : 0 < g p := hε.trans (hg1 p hp).1
      calc 2 / ε * (f p * (C / g p)) = f p / g p := by rw [hC]; field_simp
        _ < 1 - ε := this)
  exact this.congr fun p hp => by
    have hg0 : 0 < g p := hε.trans (hg1 p hp).1
    rw [hC]; field_simp

include hMul in
lemma sim_pow {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {u : ℝ → ℝ} (hu : Sim S u)
    (hu0 : ∀ p ∈ S, 0 ≤ u p) : ∀ n : ℕ, Sim S (fun p => u p ^ n) := by
  intro n
  induction n with
  | zero => exact (sim_const S 1 zero_le_one le_rfl).congr fun p _ => by simp
  | succ n ih =>
    exact (hMul S _ u hS ih hu fun p hp => ⟨pow_nonneg (hu0 p hp) n, hu0 p hp⟩).congr
      fun p _ => by ring

/-- the Möbius-type map `g₃(z) = (1-z)/(1+z)` on `[m, M] ⊂ (0,1)` -/
lemma sim_g3 (hT1 : NP_Thm1) (hMul : NP_Prop14_mul) (hComp : NP_Prop14_comp)
    (hAdd : NP_Prop14_add) (h16 : NP_Prop16) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hM : M < 1) : Sim (Set.Icc m M) (fun z => (1 - z) / (1 + z)) := by
  have hT : Set.Icc m M ⊆ Set.Icc 0 M := fun z hz => ⟨hm.le.trans hz.1, hz.2⟩
  have hnum := sim_linear hT1 hMul hComp hAdd h16 hT hM (-1/2) (1/2) (ε := (1 - M)/4)
    (by linarith) (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)
  have hden := sim_linear hT1 hMul hComp hAdd h16 hT hM (1/2) (1/2) (ε := (1 - M)/4)
    (by linarith) (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hS : Set.Icc m M ⊆ Set.Icc 0 1 := fun z hz => ⟨hm.le.trans hz.1, hz.2.trans hM.le⟩
  have := sim_div hT1 hMul hComp h16 hS hnum hden (fun z hz => by linarith [hz.2])
    (ε := min (m/2) (1/4)) (lt_min (by linarith) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
    (fun z hz => ⟨(min_le_right _ _).trans_lt (by linarith [hz.1]), by linarith [hz.2]⟩)
    (fun z hz => by
      have h1 := hz.1
      have hz0 : 0 < 1/2 * z + 1/2 := by linarith
      rw [div_lt_iff₀ hz0]
      have := min_le_left (m/2) (1/4)
      nlinarith)
  exact this.congr fun z hz => by
    rw [div_eq_div_iff (by linarith [hz.1]) (by linarith [hz.1])]; ring

include hT1 hMul hComp hAdd h16 in
/-- **NP Theorem 19** (p. 16): real-analytic `f : [a,b] → (0,1)` has a simulation on `[a,b]`
(here: with uniformly bounded expected cost), assuming the conformal step. -/
theorem sim_analytic (hConf : NP_Thm19_conformal) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x)
    (hr : ∀ x ∈ Set.Icc a b, 0 < f x ∧ f x < 1) : Sim (Set.Icc a b) f := by
  obtain ⟨t, c, n, d, r, ht, hc, hu1, hφr, hn, hsum, hser⟩ := hConf a b f ha hab hb hf
  set I := Set.Icc a b with hI
  have hI01 : I ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩
  have hI0b : I ⊆ Set.Icc 0 b := fun x hx => ⟨ha.le.trans hx.1, hx.2⟩
  have haI : a ∈ I := ⟨le_rfl, hab⟩
  have hbI : b ∈ I := ⟨hab, le_rfl⟩
  set K := b - a + 2*t with hK
  have hK0 : 0 < K := by linarith
  set u : ℝ → ℝ := fun x => (x - a + t) * K / (c * (b + t - x)) with hu
  have hu1' : ∀ x ∈ I, u x < 1 := hu1
  have hpos1 : ∀ x ∈ I, 0 < x - a + t := fun x hx => by linarith [hx.1]
  have hpos2 : ∀ x ∈ I, 0 < b + t - x := fun x hx => by linarith [hx.2]
  have hu0 : ∀ x ∈ I, 0 < u x := fun x hx => by
    exact div_pos (mul_pos (hpos1 x hx) hK0) (mul_pos hc (hpos2 x hx))
  have humono : ∀ x ∈ I, u a ≤ u x ∧ u x ≤ u b := by
    intro x hx
    have h1 := hpos1 x hx; have h2 := hpos2 x hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [hu]
    constructor
    · exact div_le_div₀ (mul_pos h1 hK0).le (by nlinarith) (mul_pos hc h2) (by nlinarith)
    · exact div_le_div₀ (by nlinarith) (by nlinarith) (mul_pos hc (by linarith)) (by nlinarith)
  -- Step 1: `u` is a ratio of two simulable linear functions
  set μ := 1 / (2 * (b - a + t)) with hμ
  have hbat : 0 < b - a + t := by linarith
  have hμ0 : 0 < μ := div_pos one_pos (by linarith)
  have hμ' : μ * (b - a + t) = 1/2 := by
    rw [hμ, div_mul_eq_mul_div, one_mul, div_eq_iff (by linarith)]; ring
  set D : ℝ → ℝ := fun x => -μ * x + μ * (b + t) with hD
  set N : ℝ → ℝ := fun x => K * μ / c * x + K * μ / c * (t - a) with hN
  have hNDu : ∀ x ∈ I, N x / D x = u x := by
    intro x hx
    have := hpos2 x hx
    simp only [hN, hD, hu]
    rw [div_eq_div_iff (by nlinarith) (by positivity)]
    field_simp; ring
  have hDb : ∀ x ∈ I, μ * t ≤ D x ∧ D x ≤ 1/2 := by
    intro x hx; simp only [hD]
    constructor <;> nlinarith [hx.1, hx.2]
  have hNlow : ∀ x ∈ I, K * μ / c * t ≤ N x := by
    intro x hx; simp only [hN]
    have : 0 ≤ K * μ / c := by positivity
    nlinarith [hx.1]
  have hNup : ∀ x ∈ I, N x < 1/2 := by
    intro x hx
    have hD0 : 0 < D x := lt_of_lt_of_le (by positivity) (hDb x hx).1
    have := hNDu x hx
    have h1 := hu1' x hx
    rw [← this, div_lt_one hD0] at h1
    linarith [(hDb x hx).2]
  have hNs : Sim I N := sim_linear hT1 hMul hComp hAdd h16 hI0b hb _ _
    (ε := min (K * μ / c * t / 2) (1/4)) (lt_min (by positivity) (by norm_num))
    (fun x hx => ⟨lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (by
        have : 0 < K * μ / c * t := by positivity
        linarith)) (hNlow x hx),
      by linarith [hNup x hx, min_le_right (K * μ / c * t / 2) (1/4)]⟩)
  have hDs : Sim I D := sim_linear hT1 hMul hComp hAdd h16 hI0b hb _ _
    (ε := min (μ * t / 2) (1/4)) (lt_min (by positivity) (by norm_num))
    (fun x hx => ⟨lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (by
        have : 0 < μ * t := by positivity
        linarith)) (hDb x hx).1,
      by linarith [(hDb x hx).2, min_le_right (μ * t / 2) (1/4)]⟩)
  set ε1 := min (min (μ * t / 2) ((1 - u b) / 2)) (1/2) with hε1
  have hub := hu1' b hbI
  have hε10 : 0 < ε1 := lt_min (lt_min (by positivity) (by linarith)) (by norm_num)
  have hε1a : ε1 ≤ μ * t / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε1b : ε1 ≤ (1 - u b) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε1c : ε1 ≤ 1/2 := min_le_right _ _
  have hus : Sim I u := by
    have := sim_div hT1 hMul hComp h16 hI01 hNs hDs
      (fun x hx => le_trans (by positivity) (hNlow x hx)) hε10 (by linarith)
      (fun x hx => ⟨by
          have := (hDb x hx).1
          have : 0 < μ * t := by positivity
          linarith,
        by linarith [(hDb x hx).2]⟩)
      (fun x hx => by rw [hNDu x hx]; linarith [(humono x hx).2])
    exact this.congr hNDu
  -- Step 2: `v = uⁿ`
  have hv : Sim I (fun x => u x ^ n) := sim_pow hMul hI01 hus (fun x hx => (hu0 x hx).le) n
  set m := u a ^ n with hm
  set M := u b ^ n with hM
  have hm0 : 0 < m := pow_pos (hu0 a haI) n
  have hvI : ∀ x ∈ I, m ≤ u x ^ n ∧ u x ^ n ≤ M := fun x hx =>
    ⟨pow_le_pow_left₀ (hu0 a haI).le (humono x hx).1 n,
      pow_le_pow_left₀ (hu0 x hx).le (humono x hx).2 n⟩
  have hmM : m ≤ M := (hvI a haI).2
  have hM1 : M < 1 := pow_lt_one₀ (hu0 b hbI).le hub hn.ne'
  -- Step 3: `φ = g₃ ∘ v`
  have hg3 := sim_g3 hT1 hMul hComp hAdd h16 hm0 hmM hM1
  have hTI : Set.Icc m M ⊆ Set.Icc 0 1 := fun z hz => ⟨hm0.le.trans hz.1, hz.2.trans hM1.le⟩
  have hφ : Sim I (fun x => (1 - u x ^ n) / (1 + u x ^ n)) :=
    hComp I (Set.Icc m M) _ (fun x => u x ^ n) hI01 hTI hg3 hv hvI
  set φ : ℝ → ℝ := fun x => (1 - u x ^ n) / (1 + u x ^ n) with hφdef
  have hφb : ∀ x ∈ I, 0 ≤ φ x ∧ φ x ≤ φ a := by
    intro x hx
    obtain ⟨h1, h2⟩ := hvI x hx
    simp only [hφdef]
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hφa1 : φ a < 1 := by
    simp only [hφdef]; rw [div_lt_one (by linarith)]; linarith
  have hφar : φ a < r := hφr a haI
  -- Step 4: the power series `F` on `φ([a,b])`
  have hcont : ContinuousOn f I := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, haI⟩ hcont
  obtain ⟨x1, hx1, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, haI⟩ hcont
  set εf := min (f x0) (1 - f x1) / 2 with hεf
  have hεf0 : 0 < εf := by
    have := (hr x0 hx0).1; have := (hr x1 hx1).2
    exact half_pos (lt_min (by linarith) (by linarith))
  have hfb : ∀ x ∈ I, εf < f x ∧ f x < 1 - εf := by
    intro x hx
    have h0 : f x0 ≤ f x := hmin hx
    have h1 : f x ≤ f x1 := hmax hx
    have := (hr x0 hx0).1; have := (hr x1 hx1).2
    have := min_le_left (f x0) (1 - f x1); have := min_le_right (f x0) (1 - f x1)
    constructor <;> linarith
  have hFval : ∀ x ∈ I, (∑' k, d k * φ x ^ k) = f x := fun x hx => (hser x hx).tsum_eq
  have hFs : Sim (φ '' I) (fun y => ∑' k, d k * y ^ k) := by
    refine sim_series hT1 hMul hComp hAdd h16 d (s := φ a) (r := r) ?_ hφa1 hφar hsum hεf0 ?_
    · rintro y ⟨x, hx, rfl⟩; exact hφb x hx
    · rintro y ⟨x, hx, rfl⟩; rw [hFval x hx]; exact hfb x hx
  -- Step 5: compose
  have := hComp I (φ '' I) _ φ hI01
    (by rintro y ⟨x, hx, rfl⟩; exact ⟨(hφb x hx).1, (hφb x hx).2.trans hφa1.le⟩)
    hFs hφ (fun x hx => Set.mem_image_of_mem φ hx)
  exact this.congr hFval

end Derived

/-- **NP Theorem 2 / Theorem 19, assembled** from the Nacu–Peres child results. -/
theorem analytic_factory_of_children (hT1 : NP_Thm1) (hMul : NP_Prop14_mul)
    (hComp : NP_Prop14_comp) (h16 : NP_Prop16) (hConf : NP_Thm19_conformal)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x)
    (hr : ∀ x ∈ Set.Icc a b, 0 < f x ∧ f x < 1) :
    ∃ (F : CoinFactory) (Cf : ℝ), 0 < Cf ∧ ∀ p ∈ Set.Icc a b,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
      factoryCost F p ≤ ENNReal.ofReal Cf := by
  obtain ⟨F, C, hF⟩ := sim_analytic hT1 hMul hComp (np_prop14_add_proved hT1 hComp) h16 hConf
    ha hab hb hf hr
  refine ⟨F, max C 1, lt_max_of_lt_right one_pos, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF p hp
  exact ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

end AuxNP

theorem solution (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x)
    (hr : ∀ x ∈ Set.Icc a b, 0 < f x ∧ f x < 1) :
  ∃ (F : CoinFactory) (Cf : ℝ), 0 < Cf ∧ ∀ p ∈ Set.Icc a b,
    factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
    factoryCost F p ≤ ENNReal.ofReal Cf :=
  AuxNP.analytic_factory_of_children np_double_factory np_factory_mul np_factory_comp
    np_factory_power_series np_conformal_reduction a b ha hab hb f hf hr
