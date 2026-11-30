-- Prove2me | Definitions.hex_8f.hex_dd.Def_ImpulseGames_IG_C4
-- name    : ImpulseGames_IG_C4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:54:48.798146+00:00
-- url     : https://prove2.me/theorems/8fddac61-4f9d-5b9c-afad-293bde86949f
-- title:
--   Impulse games: Steps 1–2 of the verification theorem (generic player)
-- statement:
--   Proof of Steps 1 and 2 of the verification theorem (Theorem 3.3) for nonzero-sum stochastic differential games with impulse controls, for a generic player $i$.
--
--   1. (Piecewise Dynkin inequality) Between consecutive intervention times, $\mathbb E\bigl[1_{\text{alive}}\bigl(e^{-\rho\tau_{n+1}}V_i(Y_{\tau_{n+1}^-}) - e^{-\rho\tau_n}V_i(Y_{\tau_n}) + \int_{\tau_n}^{\tau_{n+1}} e^{-\rho s}f_i(Y_s)\,ds\bigr)\bigr] \le 0$ when the opponent plays $\varphi_j^*$, with equality when both play $\varphi^*$. This uses the mollified supersolutions of Def_ImpulseGames_IG_C2m together with Dynkin's formula from Def_ImpulseGames_IG_C3.
--   2. (Telescoping and limits) Summing over stages, bounding the jump terms with $\mathcal M_iV_i \le V_i$ and $V_i = \mathcal H_iV_i$, and passing to the limits $N\to\infty$ and $T\to\infty$ by Fatou and dominated convergence gives
--
--   $$
--   J^i(x;\varphi_i,\varphi_j^*) \le V_i(x), \qquad V_i(x) = J^i(x;\varphi^*).
--   $$
--
--   **Formalization Note** The main results are IG.step_generic_le and IG.step_generic_eq. Imports Def_ImpulseGames_IG_C3 and Def_ImpulseGames_IG_C2m.
-- source:
--   Aïd, Basei, Callegaro, Campi, Vargiolu, arXiv:1605.00039v4, proof of Theorem 3.3, Steps 1 and 2

import Definitions.hex_e3.hex_2c.Def_ImpulseGames_IG_C3
import Definitions.hex_ea.hex_c7.Def_ImpulseGames_IG_C2m

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG.Piece

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

lemma meas_of_stop (𝔽 : Filtration ℝ≥0 m) (a : Ω → ℝ≥0)
    (ha : IsStoppingTime 𝔽 (fun ω => ((a ω : ℝ≥0) : WithTop ℝ≥0))) : Measurable a := by
  refine measurable_of_Iic fun x => ?_
  have h := 𝔽.le x _ (ha x)
  convert h using 1
  ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
  exact WithTop.coe_le_coe.symm

lemma restrict_stop (𝔽 : Filtration ℝ≥0 m) (a : Ω → ℝ≥0)
    (ha : IsStoppingTime 𝔽 (fun ω => ((a ω : ℝ≥0) : WithTop ℝ≥0)))
    (B : Set Ω) (hB : MeasurableSet[ha.measurableSpace] B) :
    IsStoppingTime 𝔽 (fun ω => ((by classical exact if ω ∈ B then (a ω : ℝ≥0∞) else ⊤ :
      ℝ≥0∞) : WithTop ℝ≥0)) := by
  classical
  intro i
  have h := hB.2 i
  convert h using 1
  ext ω
  by_cases hω : ω ∈ B
  · simp [hω]
  · simp only [hω, if_false, Set.mem_setOf_eq, Set.mem_inter_iff, false_and, iff_false]
    exact fun h => WithTop.coe_ne_top (top_le_iff.mp h)

lemma min_stop (𝔽 : Filtration ℝ≥0 m) (e : Ω → ℝ≥0∞)
    (he : IsStoppingTime 𝔽 (fun ω => (e ω : WithTop ℝ≥0))) (β : Ω → ℝ≥0)
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0))) :
    IsStoppingTime 𝔽 (fun ω => (((min (e ω) (β ω : ℝ≥0∞)).toNNReal : ℝ≥0) : WithTop ℝ≥0)) := by
  have h := he.min hβ
  convert h using 2 with ω
  have : min (e ω) (β ω : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  exact ENNReal.coe_toNNReal this

lemma gen_cont (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hb : Continuous b) (hσ : ∀ p q, Continuous fun y => σ y p q)
    (u : State d → ℝ) (hu : ContDiff ℝ 2 u) : Continuous (generator b σ u) := by
  unfold generator
  have h1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have h3 : Continuous (fderiv ℝ (fun z => fderiv ℝ u z)) := h2.continuous_fderiv (by norm_num)
  refine (h1.clm_apply hb).add (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  refine (continuous_finsetSum _ fun r _ => (hσ p r).mul (hσ q r)).mul ?_
  exact (h3.clm_apply continuous_const).clm_apply continuous_const

noncomputable def dyG (n j : ℕ) : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) / 2 ^ n

noncomputable def dyR (n : ℕ) (s : ℝ≥0) : ℝ≥0 := dyG n ⌊(2 : ℝ≥0) ^ n * s⌋₊

lemma Z_meas (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hmeas : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0)) :
    Measurable (fun p : ℝ≥0 × Ω => if τ p.2 ≤ (p.1 : ℝ≥0∞) then Y p.1 p.2 else 0) := by
  set Z : ℝ≥0 → Ω → State d := fun s ω => if τ ω ≤ (s : ℝ≥0∞) then Y s ω else 0 with hZ

  have hrc : ∀ ω s, ContinuousWithinAt (fun s => Z s ω) (Set.Ioi s) s := by
    intro ω s
    by_cases hs : τ ω ≤ (s : ℝ≥0∞)
    · have h1 : ContinuousWithinAt (fun s => Y s ω) (Set.Ioi s) s :=
        (hcont ω s hs).mono fun s' hs' => le_trans hs (by exact_mod_cast (le_of_lt hs'))
      refine h1.congr (fun s' hs' => ?_) ?_
      · have : τ ω ≤ (s' : ℝ≥0∞) := le_trans hs (by exact_mod_cast (le_of_lt hs'))
        simp [hZ, this]
      · simp [hZ, hs]
    · push Not at hs
      refine (continuousAt_const (y := (0 : State d))).continuousWithinAt.congr_of_eventuallyEq
        ?_ (by simp [hZ, not_le.2 hs])
      have : {s' : ℝ≥0 | (s' : ℝ≥0∞) < τ ω} ∈ 𝓝 s :=
        (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds hs
      filter_upwards [nhdsWithin_le_nhds this] with s' hs'
      simp [hZ, not_le.2 hs']

  have hr_gt : ∀ n s, s < dyR n s := by
    intro n s
    have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
    simp only [dyR, dyG]
    rw [lt_div_iff₀ h2, mul_comm]
    have := Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * s)
    exact_mod_cast this
  have hr_le : ∀ n s, dyR n s ≤ s + 1 / 2 ^ n := by
    intro n s
    have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
    simp only [dyR, dyG]
    rw [div_le_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne', mul_comm s]
    push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  have hr_tend : ∀ s, Tendsto (fun n => dyR n s) atTop (𝓝[>] s) := by
    intro s
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hr_gt n s⟩
    have h0 : Tendsto (fun n : ℕ => s + 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 s) := by
      have : Tendsto (fun n : ℕ => (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 0) := by
        simp only [one_div, ← inv_pow]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (inv_lt_one_of_one_lt₀ (by norm_num))
      simpa using tendsto_const_nhds.add this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => (hr_gt n s).le) (fun n => hr_le n s)
  have hmeas_n : ∀ n, Measurable (fun p : ℝ≥0 × Ω => Z (dyR n p.1) p.2) := by
    intro n
    let g : ℕ × Ω → State d := fun q => Z (dyG n q.1) q.2
    have hg : Measurable g := measurable_from_prod_countable_right fun j => hmeas (dyG n j)
    have hfl : Measurable (fun p : ℝ≥0 × Ω => (⌊(2 : ℝ≥0) ^ n * p.1⌋₊, p.2)) :=
      ((measurable_const.mul measurable_fst).nat_floor).prodMk measurable_snd
    have h3 := hg.comp hfl
    have e : (fun p : ℝ≥0 × Ω => Z (dyR n p.1) p.2) = g ∘ (fun p : ℝ≥0 × Ω => (⌊(2 : ℝ≥0) ^ n * p.1⌋₊, p.2)) := by
      funext p; simp only [Function.comp, g, dyR]
    rw [e]; exact h3
  refine measurable_of_tendsto_metrizable hmeas_n ?_
  rw [tendsto_pi_nhds]
  intro p
  exact (hrc p.2 p.1).tendsto.comp (hr_tend p.1)

lemma intInt_meas (H : ℝ × Ω → ℝ) (hH : Measurable H) (a b : Ω → ℝ) (ha : Measurable a)
    (hb : Measurable b) : Measurable (fun ω => ∫ s in a ω..b ω, H (s, ω)) := by
  have key : ∀ (a b : Ω → ℝ), Measurable a → Measurable b →
      Measurable (fun ω => ∫ s in Set.Ioc (a ω) (b ω), H (s, ω)) := by
    intro a b ha hb
    have hset : MeasurableSet {q : Ω × ℝ | a q.1 < q.2 ∧ q.2 ≤ b q.1} :=
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
    have hF : StronglyMeasurable (fun q : Ω × ℝ =>
        if a q.1 < q.2 ∧ q.2 ≤ b q.1 then H (q.2, q.1) else 0) :=
      (Measurable.ite hset (hH.comp (measurable_snd.prodMk measurable_fst))
        measurable_const).stronglyMeasurable
    have := hF.integral_prod_right' (ν := (volume : Measure ℝ))
    convert this.measurable using 1
    funext ω
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext s
    simp [Set.indicator, Set.mem_Ioc]
  have := (key a b ha hb).sub (key b a hb ha)
  convert this using 1
  funext ω
  simp [intervalIntegral]

noncomputable def Gp (ρ : ℝ) (φ ψ : State d → ℝ) (p : ℝ≥0 → State d) (x y : ℝ≥0) : ℝ :=
  Real.exp (-ρ * x) * φ (p x) - Real.exp (-ρ * y) * φ (p y)
    - ∫ s in (x : ℝ)..(y : ℝ), Real.exp (-ρ * s) * ψ (p s.toNNReal)

lemma Gp_self (ρ : ℝ) (φ ψ : State d → ℝ) (p : ℝ≥0 → State d) (x : ℝ≥0) :
    Gp ρ φ ψ p x x = 0 := by
  simp [Gp]

lemma exp_le (ρ : ℝ) (T : ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    Real.exp (-ρ * s) ≤ Real.exp (|ρ| * T) := by
  apply Real.exp_le_exp.2
  have h1 : -ρ * s ≤ |ρ| * s := by
    have := neg_abs_le ρ
    nlinarith [abs_nonneg ρ]
  have h2 : |ρ| * s ≤ |ρ| * T := mul_le_mul_of_nonneg_left hsT (abs_nonneg ρ)
  linarith

lemma mem_closure_right {p : ℝ≥0 → State d} {x y : ℝ≥0} (hxy : x < y)
    (hp : ContinuousOn p (Set.Icc x y)) {F : Set (State d)}
    (hF : ∀ s, x < s → s < y → p s ∈ F) : p y ∈ closure F := by
  have h1 : ContinuousWithinAt p (Set.Ioo x y) y :=
    (hp y ⟨hxy.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self
  refine h1.mem_closure ?_ (fun s hs => hF s hs.1 hs.2)
  rw [closure_Ioo hxy.ne]; exact ⟨hxy.le, le_rfl⟩

lemma mem_closure_left {p : ℝ≥0 → State d} {x y : ℝ≥0} (hxy : x < y)
    (hp : ContinuousOn p (Set.Icc x y)) {F : Set (State d)}
    (hF : ∀ s, x < s → s < y → p s ∈ F) : p x ∈ closure F := by
  have h1 : ContinuousWithinAt p (Set.Ioo x y) x :=
    (hp x ⟨le_rfl, hxy.le⟩).mono Set.Ioo_subset_Icc_self
  refine h1.mem_closure ?_ (fun s hs => hF s hs.1 hs.2)
  rw [closure_Ioo hxy.ne]; exact ⟨le_rfl, hxy.le⟩

lemma contOn_real {p : ℝ≥0 → State d} {x y : ℝ≥0} (hp : ContinuousOn p (Set.Icc x y)) :
    ContinuousOn (fun s : ℝ => p s.toNNReal) (Set.Icc (x : ℝ) (y : ℝ)) := by
  refine hp.comp continuous_real_toNNReal.continuousOn fun s hs => ?_
  constructor
  · rw [← Real.toNNReal_coe (r := x)]; exact Real.toNNReal_le_toNNReal hs.1
  · rw [← Real.toNNReal_coe (r := y)]; exact Real.toNNReal_le_toNNReal hs.2

lemma ptconv (ρ : ℝ) (V f : State d → ℝ) (O : Set (State d)) (hV : ContinuousOn V (closure O))
    (p : ℝ≥0 → State d) (x y : ℝ≥0) (hp : ContinuousOn p (Set.Icc x y))
    (hpO : ∀ s ∈ Set.Icc x y, p s ∈ closure O)
    (hint : IntervalIntegrable (fun s : ℝ => Real.exp (-ρ * s) * f (p s.toNNReal))
      volume (x : ℝ) (y : ℝ))
    (an bn : ℕ → ℝ≥0) (a b : ℝ≥0) (han : ∀ n, x ≤ an n) (hanb : ∀ n, an n ≤ bn n)
    (hbn : ∀ n, bn n ≤ y) (ha : Tendsto an atTop (𝓝 a)) (hb : Tendsto bn atTop (𝓝 b)) :
    Tendsto (fun n => Gp ρ V f p (an n) (bn n)) atTop (𝓝 (Gp ρ V f p a b)) := by
  set E : ℝ≥0 → ℝ := fun t => Real.exp (-ρ * t) * V (p t) with hEdef
  have hE : ContinuousOn E (Set.Icc x y) := by
    have : Continuous fun t : ℝ≥0 => Real.exp (-ρ * (t : ℝ)) := by fun_prop
    exact this.continuousOn.mul (hV.comp hp hpO)
  have hlim : ∀ (cn : ℕ → ℝ≥0) (c : ℝ≥0), Tendsto cn atTop (𝓝 c) →
      (∀ n, cn n ∈ Set.Icc x y) → Tendsto (fun n => E (cn n)) atTop (𝓝 (E c)) := by
    intro cn c hc hmem
    have hcm : c ∈ Set.Icc x y := isClosed_Icc.mem_of_tendsto hc (Eventually.of_forall hmem)
    exact (hE c hcm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc, Eventually.of_forall hmem⟩)
  set h : ℝ → ℝ := fun s => Real.exp (-ρ * s) * f (p s.toNNReal) with hh
  set F : ℝ → ℝ := fun t => ∫ s in (x : ℝ)..t, h s with hF
  have hFc : ContinuousOn F (Set.uIcc (x : ℝ) (y : ℝ)) :=
    intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  have hsub : ∀ c : ℝ≥0, x ≤ c → c ≤ y → (c : ℝ) ∈ Set.uIcc (x : ℝ) (y : ℝ) := by
    intro c h1 h2
    rw [Set.uIcc_of_le (by exact_mod_cast h1.trans h2)]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hint' : ∀ c : ℝ≥0, x ≤ c → c ≤ y → IntervalIntegrable h volume (x : ℝ) (c : ℝ) := by
    intro c h1 h2
    refine hint.mono_set ?_
    exact Set.uIcc_subset_uIcc Set.left_mem_uIcc (hsub c h1 h2)
  have hFlim : ∀ (cn : ℕ → ℝ≥0) (c : ℝ≥0), Tendsto cn atTop (𝓝 c) →
      (∀ n, cn n ∈ Set.Icc x y) → Tendsto (fun n => F (cn n)) atTop (𝓝 (F c)) := by
    intro cn c hc hmem
    have hcm : c ∈ Set.Icc x y := isClosed_Icc.mem_of_tendsto hc (Eventually.of_forall hmem)
    have hc' : Tendsto (fun n => (cn n : ℝ)) atTop (𝓝 (c : ℝ)) :=
      (NNReal.continuous_coe.tendsto c).comp hc
    exact (hFc _ (hsub c hcm.1 hcm.2)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hc', Eventually.of_forall fun n =>
        hsub _ (hmem n).1 (hmem n).2⟩)
  have hGp : ∀ c₁ c₂ : ℝ≥0, x ≤ c₁ → c₁ ≤ y → x ≤ c₂ → c₂ ≤ y →
      Gp ρ V f p c₁ c₂ = E c₁ - E c₂ - (F c₂ - F c₁) := by
    intro c₁ c₂ h1 h2 h3 h4
    simp only [Gp, hEdef, hF]
    rw [intervalIntegral.integral_interval_sub_left (hint' c₂ h3 h4) (hint' c₁ h1 h2)]
  have hmemA : ∀ n, an n ∈ Set.Icc x y := fun n => ⟨han n, (hanb n).trans (hbn n)⟩
  have hmemB : ∀ n, bn n ∈ Set.Icc x y := fun n => ⟨(han n).trans (hanb n), hbn n⟩
  have haI : a ∈ Set.Icc x y := isClosed_Icc.mem_of_tendsto ha (Eventually.of_forall hmemA)
  have hbI : b ∈ Set.Icc x y := isClosed_Icc.mem_of_tendsto hb (Eventually.of_forall hmemB)
  rw [hGp a b haI.1 haI.2 hbI.1 hbI.2]
  have e : (fun n => Gp ρ V f p (an n) (bn n)) =
      fun n => E (an n) - E (bn n) - (F (bn n) - F (an n)) := by
    funext n; exact hGp _ _ (hmemA n).1 (hmemA n).2 (hmemB n).1 (hmemB n).2
  rw [e]
  exact ((hlim an a ha hmemA).sub (hlim bn b hb hmemB)).sub
    ((hFlim bn b hb hmemB).sub (hFlim an a ha hmemA))

lemma nonneg_of_tendsto (P : Measure Ω) (Fn : ℕ → Ω → ℝ) (F g : Ω → ℝ)
    (hFn : ∀ n, AEStronglyMeasurable (Fn n) P) (hg : Integrable g P)
    (hbd : ∀ n, ∀ᵐ ω ∂P, ‖Fn n ω‖ ≤ g ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Fn n ω) atTop (𝓝 (F ω)))
    (hpos : ∀ n, 0 ≤ ∫ ω, Fn n ω ∂P) : 0 ≤ ∫ ω, F ω ∂P := by
  have := tendsto_integral_of_dominated_convergence g hFn hg hbd hlim
  exact ge_of_tendsto' this hpos

lemma exists_g {O : Set (State d)} (hO : IsOpen O) :
    ∃ g : State d → ℝ, Continuous g ∧ ∀ y, y ∈ O ↔ 0 < g y := by
  by_cases h : Oᶜ.Nonempty
  · refine ⟨fun y => Metric.infDist y Oᶜ, Metric.continuous_infDist_pt _, fun y => ?_⟩
    rw [← hO.isClosed_compl.notMem_iff_infDist_pos h, Set.mem_compl_iff, not_not]
  · refine ⟨fun _ => 1, continuous_const, fun y => ?_⟩
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    simp [h]

lemma exhaust {O : Set (State d)} (hO : IsOpen O) :
    ∃ U K : ℕ → Set (State d), (∀ n, IsOpen (U n)) ∧ (∀ n, IsCompact (K n)) ∧
      (∀ n, U n ⊆ K n) ∧ (∀ n, K n ⊆ U (n + 1)) ∧ (∀ n, K n ⊆ O) ∧
      (∀ y ∈ O, ∃ n, y ∈ U n) := by
  obtain ⟨g, hg, hgO⟩ := exists_g hO
  refine ⟨fun n => {y | ‖y‖ < n + 1 ∧ 1 / ((n : ℝ) + 1) < g y},
    fun n => {y | ‖y‖ ≤ n + 1 ∧ 1 / ((n : ℝ) + 1) ≤ g y}, fun n => ?_, fun n => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_, fun y hy => ?_⟩
  · exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hg)
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const hg)
    · refine (Metric.isBounded_closedBall (x := (0 : State d)) (r := n + 1)).subset ?_
      intro y hy; simpa using hy.1
  · intro y hy; exact ⟨hy.1.le, hy.2.le⟩
  · intro y hy
    refine ⟨by have := hy.1; push_cast; linarith, lt_of_lt_of_le ?_ hy.2⟩
    push_cast
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  · intro y hy
    exact (hgO y).2 (lt_of_lt_of_le (by positivity) hy.2)
  · have hpos := (hgO y).1 hy
    obtain ⟨n1, hn1⟩ := exists_nat_gt ‖y‖
    obtain ⟨n2, hn2⟩ := exists_nat_one_div_lt hpos
    refine ⟨max n1 n2, ?_, ?_⟩
    · have : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left _ _
      show ‖y‖ < ((max n1 n2 : ℕ) : ℝ) + 1
      linarith
    · show 1 / (((max n1 n2 : ℕ) : ℝ) + 1) < g y
      refine lt_of_le_of_lt ?_ hn2
      apply one_div_le_one_div_of_le (by positivity)
      have : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right _ _
      linarith

lemma exhaust_compact {O : Set (State d)} (U K : ℕ → Set (State d)) (hU : ∀ n, IsOpen (U n))
    (hUK : ∀ n, U n ⊆ K n) (hKU : ∀ n, K n ⊆ U (n + 1)) (hcov : ∀ y ∈ O, ∃ n, y ∈ U n)
    {C : Set (State d)} (hC : IsCompact C) (hCO : C ⊆ O) : ∃ n, C ⊆ U n := by
  have hmono : Monotone U := monotone_nat_of_le_succ fun n => (hUK n).trans (hKU n)
  refine hC.elim_directed_cover U hU (fun y hy => ?_) hmono.directed_le
  obtain ⟨n, hn⟩ := hcov y (hCO hy)
  exact Set.mem_iUnion.2 ⟨n, hn⟩

lemma Gmeas (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hZ : Measurable (fun p : ℝ≥0 × Ω => if τ p.2 ≤ (p.1 : ℝ≥0∞) then Y p.1 p.2 else 0))
    (ρ : ℝ) (φ ψ : State d → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (a c : Ω → ℝ≥0) (ha : Measurable a) (hc : Measurable c) (hac : ∀ ω, a ω ≤ c ω)
    (B : Set Ω) (hB : MeasurableSet B) (hτa : ∀ ω ∈ B, τ ω ≤ a ω) :
    Measurable (B.indicator fun ω => Gp ρ φ ψ (fun s => Y s ω) (a ω) (c ω)) := by
  set Zj := fun p : ℝ≥0 × Ω => if τ p.2 ≤ (p.1 : ℝ≥0∞) then Y p.1 p.2 else 0 with hZj
  have hF : Measurable fun ω => Gp ρ φ ψ (fun s => Zj (s, ω)) (a ω) (c ω) := by
    simp only [Gp]
    have hexp : ∀ t : Ω → ℝ≥0, Measurable t →
        Measurable fun ω => Real.exp (-ρ * (t ω : ℝ)) * φ (Zj (t ω, ω)) := by
      intro t ht
      exact (Real.measurable_exp.comp (measurable_const.mul
        (measurable_coe_nnreal_real.comp ht))).mul (hφ.comp (hZ.comp (ht.prodMk measurable_id)))
    refine ((hexp a ha).sub (hexp c hc)).sub ?_
    refine intInt_meas (fun q => Real.exp (-ρ * q.1) * ψ (Zj (q.1.toNNReal, q.2))) ?_ _ _
      (measurable_coe_nnreal_real.comp ha) (measurable_coe_nnreal_real.comp hc)
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (hψ.comp (hZ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)))
  convert hF.indicator hB using 1
  refine Set.indicator_congr fun ω hω => ?_
  have hτ := hτa ω hω
  simp only [Gp, hZj]
  have h1 : τ ω ≤ (c ω : ℝ≥0∞) := hτ.trans (by exact_mod_cast hac ω)
  rw [if_pos hτ, if_pos h1]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (by exact_mod_cast hac ω)] at hs
  have : τ ω ≤ ((s.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    refine hτ.trans ?_
    have : a ω ≤ s.toNNReal := by
      rw [← Real.toNNReal_coe (r := a ω)]; exact Real.toNNReal_le_toNNReal hs.1
    exact_mod_cast this
  simp only [this, if_true]

lemma toNN_mem {x y : ℝ≥0} {s : ℝ} (hs : s ∈ Set.Icc (x : ℝ) (y : ℝ)) :
    s.toNNReal ∈ Set.Icc x y := by
  constructor
  · rw [← Real.toNNReal_coe (r := x)]; exact Real.toNNReal_le_toNNReal hs.1
  · rw [← Real.toNNReal_coe (r := y)]; exact Real.toNNReal_le_toNNReal hs.2

lemma iint (ρ : ℝ) (ψ : State d → ℝ) (S : Set (State d)) (hψ : ContinuousOn ψ S)
    (p : ℝ≥0 → State d) (x y : ℝ≥0) (hxy : x ≤ y) (hp : ContinuousOn p (Set.Icc x y))
    (hpS : ∀ s ∈ Set.Icc x y, p s ∈ S) :
    IntervalIntegrable (fun s : ℝ => Real.exp (-ρ * s) * ψ (p s.toNNReal)) volume
      (x : ℝ) (y : ℝ) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by exact_mod_cast hxy)]
  have h1 : Continuous fun s : ℝ => Real.exp (-ρ * s) := by fun_prop
  exact h1.continuousOn.mul (hψ.comp (contOn_real hp) fun s hs => hpS _ (toNN_mem hs))

lemma Gcongr (ρ : ℝ) (V f : State d → ℝ) (O : Set (State d)) (p : ℝ≥0 → State d)
    (x y : ℝ≥0) (hxy : x ≤ y)
    (h : x < y → (∀ s ∈ Set.Icc x y, p s ∈ closure O) ∧ ∀ s, x < s → s < y → p s ∈ O) :
    Gp ρ (by classical exact (closure O).piecewise V 0) (by classical exact O.piecewise f 0)
      p x y = Gp ρ V f p x y := by
  classical
  rcases hxy.lt_or_eq with h' | rfl
  · obtain ⟨h1, h2⟩ := h h'
    simp only [Gp]
    rw [Set.piecewise_eq_of_mem _ _ _ (h1 x ⟨le_rfl, hxy⟩),
      Set.piecewise_eq_of_mem _ _ _ (h1 y ⟨hxy, le_rfl⟩)]
    congr 1
    have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
    rw [intervalIntegral.integral_of_le hxy', intervalIntegral.integral_of_le hxy',
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1.le
    have hm : p s.toNNReal ∈ O := h2 _ (Real.lt_toNNReal_iff_coe_lt.2 hs.1)
      ((Real.toNNReal_lt_iff_lt_coe hs0).2 hs.2)
    simp only [Set.piecewise_eq_of_mem _ _ _ hm]
  · simp [Gp_self]

lemma Gbound (ρ : ℝ) (φ ψ : State d → ℝ) (p : ℝ≥0 → State d) (x y T : ℝ≥0) (hxy : x ≤ y)
    (hyT : y ≤ T) (M1 M2 : ℝ) (h1 : |φ (p x)| ≤ M1) (h2 : |φ (p y)| ≤ M1)
    (h3 : ∀ s ∈ Set.Icc x y, |ψ (p s)| ≤ M2) :
    |Gp ρ φ ψ p x y| ≤ Real.exp (|ρ| * T) * (2 * M1 + T * M2) := by
  have hE : ∀ t : ℝ≥0, t ≤ T → Real.exp (-ρ * t) ≤ Real.exp (|ρ| * T) :=
    fun t ht => exp_le ρ T t t.2 (by exact_mod_cast ht)
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) (h3 x ⟨le_rfl, hxy⟩)
  have hint : ‖∫ s in (x : ℝ)..(y : ℝ), Real.exp (-ρ * s) * ψ (p s.toNNReal)‖ ≤
      (Real.exp (|ρ| * T) * M2) * |(y : ℝ) - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le (by exact_mod_cast hxy)] at hs
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1.le
    have hmem := toNN_mem (x := x) (y := y) ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine mul_le_mul ?_ (h3 _ hmem) (abs_nonneg _) (Real.exp_pos _).le
    exact exp_le ρ T s hs0 (hs.2.trans (by exact_mod_cast hyT))
  have hyx : |(y : ℝ) - x| ≤ T := by
    rw [abs_of_nonneg (by simp only [sub_nonneg]; exact_mod_cast hxy)]
    have : (y : ℝ) ≤ T := by exact_mod_cast hyT
    linarith [x.2]
  rw [Real.norm_eq_abs] at hint
  have e1 : |Real.exp (-ρ * x) * φ (p x)| ≤ Real.exp (|ρ| * T) * M1 := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul (hE x (hxy.trans hyT)) h1 (abs_nonneg _) (Real.exp_pos _).le
  have e2 : |Real.exp (-ρ * y) * φ (p y)| ≤ Real.exp (|ρ| * T) * M1 := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul (hE y hyT) h2 (abs_nonneg _) (Real.exp_pos _).le
  have e3 : Real.exp (|ρ| * T) * M2 * |(y : ℝ) - x| ≤ Real.exp (|ρ| * T) * M2 * T :=
    mul_le_mul_of_nonneg_left hyx (mul_nonneg (Real.exp_pos _).le hM2)
  simp only [Gp]
  calc _ ≤ |Real.exp (-ρ * x) * φ (p x)| + |Real.exp (-ρ * y) * φ (p y)|
        + |∫ s in (x : ℝ)..(y : ℝ), Real.exp (-ρ * s) * ψ (p s.toNNReal)| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
    _ ≤ _ := by nlinarith

lemma Gp_sub (ρ : ℝ) (φ₁ φ₂ ψ₁ ψ₂ : State d → ℝ) (p : ℝ≥0 → State d) (x y : ℝ≥0)
    (h1 : IntervalIntegrable (fun s : ℝ => Real.exp (-ρ * s) * ψ₁ (p s.toNNReal)) volume
      (x : ℝ) (y : ℝ))
    (h2 : IntervalIntegrable (fun s : ℝ => Real.exp (-ρ * s) * ψ₂ (p s.toNNReal)) volume
      (x : ℝ) (y : ℝ)) :
    Gp ρ φ₁ ψ₁ p x y - Gp ρ φ₂ ψ₂ p x y = Gp ρ (φ₁ - φ₂) (ψ₁ - ψ₂) p x y := by
  simp only [Gp, Pi.sub_apply, mul_sub]
  rw [intervalIntegral.integral_sub h1 h2]
  ring

lemma Glow (ρ : ℝ) (φ ψ : State d → ℝ) (p : ℝ≥0 → State d) (x y T : ℝ≥0) (hxy : x ≤ y)
    (hyT : y ≤ T) (ε : ℝ) (hε : 0 < ε) (h1 : |φ (p x)| ≤ ε) (h2 : |φ (p y)| ≤ ε)
    (h3 : ∀ s ∈ Set.Icc x y, ψ (p s) ≤ ε)
    (hint : IntervalIntegrable (fun s : ℝ => Real.exp (-ρ * s) * ψ (p s.toNNReal)) volume
      (x : ℝ) (y : ℝ)) :
    -(Real.exp (|ρ| * T) * ε * (2 + T)) ≤ Gp ρ φ ψ p x y := by
  set E := Real.exp (|ρ| * T)
  have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hI : ∫ s in (x : ℝ)..(y : ℝ), Real.exp (-ρ * s) * ψ (p s.toNNReal) ≤
      ∫ _ in (x : ℝ)..(y : ℝ), E * ε := by
    refine intervalIntegral.integral_mono_on hxy' hint intervalIntegrable_const fun s hs => ?_
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
    calc Real.exp (-ρ * s) * ψ (p s.toNNReal) ≤ Real.exp (-ρ * s) * ε :=
          mul_le_mul_of_nonneg_left (h3 _ (toNN_mem hs)) (Real.exp_pos _).le
      _ ≤ E * ε := mul_le_mul_of_nonneg_right
          (exp_le ρ T s hs0 (hs.2.trans (by exact_mod_cast hyT))) hε.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have hyx : (y : ℝ) - x ≤ T := by
    have : (y : ℝ) ≤ T := by exact_mod_cast hyT
    linarith [x.2]
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : -(E * ε) ≤ Real.exp (-ρ * x) * φ (p x) := by
    have := abs_le.1 h1
    have hx := exp_le ρ T x x.2 (by exact_mod_cast hxy.trans hyT)
    have hpx : 0 < Real.exp (-ρ * x) := Real.exp_pos _
    nlinarith
  have e2 : Real.exp (-ρ * y) * φ (p y) ≤ E * ε := by
    have := abs_le.1 h2
    have hy := exp_le ρ T y y.2 (by exact_mod_cast hyT)
    have hpy : 0 < Real.exp (-ρ * y) := Real.exp_pos _
    nlinarith
  have e3 : ((y : ℝ) - x) * (E * ε) ≤ T * (E * ε) :=
    mul_le_mul_of_nonneg_right hyx (by positivity)
  simp only [Gp]
  nlinarith

lemma GmeasO (τ : Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → State d)
    (hZ : Measurable (fun p : ℝ≥0 × Ω => if τ p.2 ≤ (p.1 : ℝ≥0∞) then Y p.1 p.2 else 0))
    (ρ : ℝ) (O : Set (State d)) (hO : IsOpen O) (V f : State d → ℝ)
    (hV : ContinuousOn V (closure O)) (hf : ContinuousOn f O)
    (a c : Ω → ℝ≥0) (ha : Measurable a) (hc : Measurable c) (hac : ∀ ω, a ω ≤ c ω)
    (B : Set Ω) (hB : MeasurableSet B) (hτa : ∀ ω ∈ B, τ ω ≤ a ω)
    (hpath : ∀ ω ∈ B, a ω < c ω → (∀ s ∈ Set.Icc (a ω) (c ω), Y s ω ∈ closure O) ∧
      ∀ s, a ω < s → s < c ω → Y s ω ∈ O) :
    Measurable (B.indicator fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (c ω)) := by
  classical
  have hV' : Measurable ((closure O).piecewise V 0) :=
    hV.measurable_piecewise continuousOn_const isClosed_closure.measurableSet
  have hf' : Measurable (O.piecewise f 0) :=
    hf.measurable_piecewise continuousOn_const hO.measurableSet
  have := Gmeas τ Y hZ ρ _ _ hV' hf' a c ha hc hac B hB hτa
  convert this using 1
  refine Set.indicator_congr fun ω hω => ?_
  exact (Gcongr ρ V f O _ _ _ (hac ω) (hpath ω hω)).symm

variable {P : Measure Ω} {𝔽 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → (Fin k → ℝ)}

lemma Zmeas_of (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y) :
    Measurable (fun p : ℝ≥0 × Ω => if τ p.2 ≤ (p.1 : ℝ≥0∞) then Y p.1 p.2 else 0) :=
  Z_meas τ Y hY.1 (fun s => (hY.2.1 s).mono (𝔽.le s) le_rfl)

lemma S1 (hW : IsBrownianBasis P 𝔽 W)
    (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
    (O : Set (State d)) (hO : IsOpen O) (V f : State d → ℝ)
    (hV : ContinuousOn V (closure O)) (hf : ContinuousOn f O) (ρ : ℝ)
    (happrox : ∀ K : Set (State d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
        ∀ y ∈ K, |u y - V y| ≤ ε ∧ generator b σ u y - ρ * u y + f y ≤ ε)
    (a c : Ω → ℝ≥0)
    (ha : IsStoppingTime 𝔽 (fun ω => ((a ω : ℝ≥0) : WithTop ℝ≥0)))
    (hc : IsStoppingTime 𝔽 (fun ω => ((c ω : ℝ≥0) : WithTop ℝ≥0)))
    (hac : ∀ ω, a ω ≤ c ω) (T : ℝ≥0) (hcT : ∀ ω, c ω ≤ T)
    (B : Set Ω) (hB : MeasurableSet[ha.measurableSpace] B)
    (hτa : ∀ ω ∈ B, τ ω ≤ a ω) (C : Set (State d)) (hC : IsCompact C) (hCO : C ⊆ O)
    (hpC : ∀ ω ∈ B, ∀ s, a ω ≤ s → s ≤ c ω → Y s ω ∈ C) :
    0 ≤ ∫ ω, B.indicator (fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (c ω)) ω ∂P := by
  have : IsProbabilityMeasure P := hW.1
  have hBm : MeasurableSet B := ha.measurableSpace_le _ hB
  obtain ⟨K0, hbL, hσL⟩ := hbσ
  have hZ := Zmeas_of τ ζ Y b σ hY
  have ham := meas_of_stop 𝔽 a ha
  have hcm := meas_of_stop 𝔽 c hc
  have hpc : ∀ ω ∈ B, ContinuousOn (fun s => Y s ω) (Set.Icc (a ω) (c ω)) := fun ω hω =>
    (hY.1 ω).mono fun s hs => (hτa ω hω).trans (by exact_mod_cast hs.1)
  have hpC' : ∀ ω ∈ B, ∀ s ∈ Set.Icc (a ω) (c ω), Y s ω ∈ C := fun ω hω s hs =>
    hpC ω hω s hs.1 hs.2
  set E := Real.exp (|ρ| * T)

  obtain ⟨MV, hMV⟩ := hC.exists_bound_of_continuousOn (hV.mono (hCO.trans subset_closure))
  obtain ⟨Mf, hMf⟩ := hC.exists_bound_of_continuousOn (hf.mono hCO)
  have hGmeas : Measurable (B.indicator fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (c ω)) :=
    GmeasO τ Y hZ ρ O hO V f hV hf a c ham hcm hac B hBm hτa fun ω hω _ =>
      ⟨fun s hs => subset_closure (hCO (hpC' ω hω s hs)),
       fun s h1 h2 => hCO (hpC' ω hω s ⟨h1.le, h2.le⟩)⟩
  have hGint : Integrable (B.indicator fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (c ω)) P := by
    refine Integrable.of_bound hGmeas.aestronglyMeasurable (E * (2 * max MV 0 + T * max Mf 0))
      (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]
      refine Gbound ρ V f _ (a ω) (c ω) T (hac ω) (hcT ω) _ _ ?_ ?_ ?_
      · exact (hMV _ (hpC' ω hω _ ⟨le_rfl, hac ω⟩)).trans (le_max_left _ _)
      · exact (hMV _ (hpC' ω hω _ ⟨hac ω, le_rfl⟩)).trans (le_max_left _ _)
      · exact fun s hs => (hMf _ (hpC' ω hω s hs)).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hω, norm_zero]
      positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (E * (2 + T)) with hεdef
  have hET : 0 < E * (2 + T) := by positivity
  have hε : 0 < ε := div_pos hδ hET
  have hεδ : E * ε * (2 + T) = δ := by
    rw [hεdef, mul_assoc, mul_comm ε, ← mul_assoc]
    exact mul_div_cancel₀ δ hET.ne'
  obtain ⟨u, hu2, hucs, hu⟩ := happrox C hC hCO ε hε
  have hLc : Continuous (generator b σ u) :=
    gen_cont b σ hbL.continuous (fun p q => (hσL p q).continuous) u hu2
  set ψ : State d → ℝ := fun y => -(generator b σ u y - ρ * u y) with hψ
  have hψc : Continuous ψ := (hLc.sub (continuous_const.mul hu2.continuous)).neg
  have hD := dynkin_C2c P 𝔽 W hW b σ ⟨K0, hbL, hσL⟩ τ ζ Y hY u hu2 hucs ρ a c ha hc hac T hcT
    B hB hτa
  have hH0 : ∫ ω, B.indicator (fun ω => Gp ρ u ψ (fun s => Y s ω) (a ω) (c ω)) ω ∂P = 0 := by
    rw [← neg_eq_zero, ← integral_neg, ← hD]
    congr 1; funext ω
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω, Gp, hψ, mul_neg, intervalIntegral.integral_neg]
      ring
    · simp [Set.indicator_of_notMem hω]
  obtain ⟨Mu, hMu⟩ := hC.exists_bound_of_continuousOn hu2.continuous.continuousOn
  obtain ⟨Mψ, hMψ⟩ := hC.exists_bound_of_continuousOn hψc.continuousOn
  have hHmeas : Measurable (B.indicator fun ω => Gp ρ u ψ (fun s => Y s ω) (a ω) (c ω)) :=
    Gmeas τ Y hZ ρ u ψ hu2.continuous.measurable hψc.measurable a c ham hcm hac B hBm hτa
  have hHint : Integrable (B.indicator fun ω => Gp ρ u ψ (fun s => Y s ω) (a ω) (c ω)) P := by
    refine Integrable.of_bound hHmeas.aestronglyMeasurable (E * (2 * max Mu 0 + T * max Mψ 0))
      (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]
      refine Gbound ρ u ψ _ (a ω) (c ω) T (hac ω) (hcT ω) _ _ ?_ ?_ ?_
      · exact (hMu _ (hpC' ω hω _ ⟨le_rfl, hac ω⟩)).trans (le_max_left _ _)
      · exact (hMu _ (hpC' ω hω _ ⟨hac ω, le_rfl⟩)).trans (le_max_left _ _)
      · exact fun s hs => (hMψ _ (hpC' ω hω s hs)).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hω, norm_zero]
      positivity
  have hlow : ∀ ω, -(E * ε * (2 + T)) ≤
      B.indicator (fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (c ω)) ω -
      B.indicator (fun ω => Gp ρ u ψ (fun s => Y s ω) (a ω) (c ω)) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have hi1 := iint ρ f O hf (fun s => Y s ω) (a ω) (c ω) (hac ω) (hpc ω hω)
        fun s hs => hCO (hpC' ω hω s hs)
      have hi2 := iint ρ ψ Set.univ hψc.continuousOn (fun s => Y s ω) (a ω) (c ω) (hac ω)
        (hpc ω hω) fun s _ => Set.mem_univ _
      have e := Gp_sub ρ V u f ψ (fun s => Y s ω) (a ω) (c ω) hi1 hi2
      rw [e]
      have hi3 := iint ρ (f - ψ) O (hf.sub hψc.continuousOn) (fun s => Y s ω) (a ω) (c ω)
        (hac ω) (hpc ω hω) fun s hs => hCO (hpC' ω hω s hs)
      refine Glow ρ (V - u) (f - ψ) (fun s => Y s ω) (a ω) (c ω) T (hac ω) (hcT ω) ε hε ?_ ?_ ?_ hi3
      · rw [Pi.sub_apply, abs_sub_comm]; exact (hu _ (hpC' ω hω _ ⟨le_rfl, hac ω⟩)).1
      · rw [Pi.sub_apply, abs_sub_comm]; exact (hu _ (hpC' ω hω _ ⟨hac ω, le_rfl⟩)).1
      · intro s hs
        have := (hu _ (hpC' ω hω s hs)).2
        simp only [Pi.sub_apply, hψ]
        linarith
    · simp [Set.indicator_of_notMem hω]
      positivity
  have hint := integral_mono (integrable_const (-(E * ε * (2 + T)))) (hGint.sub hHint) hlow
  simp only [Pi.sub_apply] at hint
  rw [integral_sub hGint hHint, hH0, integral_const] at hint
  simp only [probReal_univ, smul_eq_mul, one_mul, sub_zero] at hint
  linarith

lemma expint (ρ : ℝ) (g : ℝ → ℝ) (x y : ℝ) (hg : IntervalIntegrable g volume x y) :
    IntervalIntegrable (fun s => Real.exp (-ρ * s) * g s) volume x y :=
  hg.continuousOn_mul (by fun_prop)

lemma intbound (ρ : ℝ) (g : ℝ → ℝ) (x x' y' y T : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ x') (h2 : x' ≤ y')
    (h3 : y' ≤ y) (h4 : y ≤ T) (hg : IntervalIntegrable g volume x y) :
    |∫ s in x'..y', Real.exp (-ρ * s) * g s| ≤
      Real.exp (|ρ| * T) * ∫ s in x..y, |g s| := by
  have hg' : IntervalIntegrable g volume x' y' := hg.mono_set (by
    rw [Set.uIcc_of_le h2, Set.uIcc_of_le (h1.trans (h2.trans h3))]
    exact Set.Icc_subset_Icc h1 h3)
  refine (intervalIntegral.abs_integral_le_integral_abs h2).trans ?_
  calc ∫ s in x'..y', |Real.exp (-ρ * s) * g s|
      ≤ ∫ s in x'..y', Real.exp (|ρ| * T) * |g s| := by
        refine intervalIntegral.integral_mono_on h2 (expint ρ g _ _ hg').abs
          (hg'.abs.const_mul _) fun s hs => ?_
        rw [abs_mul, Real.abs_exp]
        exact mul_le_mul_of_nonneg_right (exp_le ρ T s (h0.trans (h1.trans hs.1))
          (hs.2.trans (h3.trans h4))) (abs_nonneg _)
    _ = Real.exp (|ρ| * T) * ∫ s in x'..y', |g s| := intervalIntegral.integral_const_mul _ _
    _ ≤ Real.exp (|ρ| * T) * ∫ s in x..y, |g s| := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact intervalIntegral.integral_mono_interval h1 h2 h3
          (Eventually.of_forall fun s => abs_nonneg _) hg.abs

lemma dombound (ρ : ℝ) (V f : State d → ℝ) (p : ℝ≥0 → State d) (x x' y' y T : ℝ≥0)
    (h1 : x ≤ x') (h2 : x' ≤ y') (h3 : y' ≤ y) (h4 : y ≤ T) (G : ℝ)
    (hG : x < y → ∀ s, x ≤ s → s ≤ y → |V (p s)| ≤ G)
    (hfi : x < y → IntervalIntegrable (fun s : ℝ => f (p s.toNNReal)) volume (x : ℝ) (y : ℝ)) :
    |Gp ρ V f p x' y'| ≤ Real.exp (|ρ| * T) *
      (2 * |G| + ∫ s in (x : ℝ)..(y : ℝ), |f (p s.toNNReal)|) := by
  have hI0 : 0 ≤ ∫ s in (x : ℝ)..(y : ℝ), |f (p s.toNNReal)| :=
    intervalIntegral.integral_nonneg (by exact_mod_cast h1.trans (h2.trans h3))
      fun s _ => abs_nonneg _
  rcases h2.lt_or_eq with h2' | rfl
  · have hxy : x < y := lt_of_le_of_lt h1 (lt_of_lt_of_le h2' h3)
    have hb := intbound ρ (fun s : ℝ => f (p s.toNNReal)) x x' y' y T x.2
      (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
      (by exact_mod_cast h4) (hfi hxy)
    have ha := hG hxy x' h1 (h2.trans h3)
    have hb' := hG hxy y' (h1.trans h2) h3
    have e1 : |Real.exp (-ρ * x') * V (p x')| ≤ Real.exp (|ρ| * T) * |G| := by
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul (exp_le ρ T x' x'.2 (by exact_mod_cast h2.trans (h3.trans h4)))
        (ha.trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le
    have e2 : |Real.exp (-ρ * y') * V (p y')| ≤ Real.exp (|ρ| * T) * |G| := by
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul (exp_le ρ T y' y'.2 (by exact_mod_cast h3.trans h4))
        (hb'.trans (le_abs_self _)) (abs_nonneg _) (Real.exp_pos _).le
    simp only [Gp]
    calc _ ≤ |Real.exp (-ρ * x') * V (p x')| + |Real.exp (-ρ * y') * V (p y')|
          + |∫ s in (x' : ℝ)..(y' : ℝ), Real.exp (-ρ * s) * f (p s.toNNReal)| := by
            refine (abs_sub _ _).trans ?_
            gcongr
            exact abs_sub _ _
      _ ≤ _ := by nlinarith
  · rw [Gp_self, abs_zero]
    positivity

lemma S2 (hW : IsBrownianBasis P 𝔽 W)
    (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
    (O : Set (State d)) (hO : IsOpen O) (V f : State d → ℝ)
    (hV : ContinuousOn V (closure O)) (hf : ContinuousOn f O) (ρ : ℝ)
    (happrox : ∀ K : Set (State d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
        ∀ y ∈ K, |u y - V y| ≤ ε ∧ generator b σ u y - ρ * u y + f y ≤ ε)
    (a β : Ω → ℝ≥0)
    (ha : IsStoppingTime 𝔽 (fun ω => ((a ω : ℝ≥0) : WithTop ℝ≥0)))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (haβ : ∀ ω, a ω ≤ β ω) (T : ℝ≥0) (hβT : ∀ ω, β ω ≤ T)
    (B : Set Ω) (hB : MeasurableSet[ha.measurableSpace] B)
    (hτa : ∀ ω ∈ B, τ ω ≤ a ω)
    (hstart : ∀ ω ∈ B, a ω < β ω → Y (a ω) ω ∈ O)
    (hpath : ∀ ω ∈ B, ∀ s : ℝ≥0, a ω < s → s < β ω → Y s ω ∈ O)
    (Gd Fd : Ω → ℝ) (hGd : Integrable Gd P) (hFd : Integrable Fd P)
    (hdom : ∀ᵐ ω ∂P, ω ∈ B → a ω < β ω →
      ∀ s : ℝ≥0, a ω ≤ s → s ≤ β ω → |V (Y s ω)| ≤ Gd ω)
    (hfii : ∀ᵐ ω ∂P, ω ∈ B → a ω < β ω →
      IntervalIntegrable (fun s : ℝ => f (Y s.toNNReal ω)) volume (a ω : ℝ) (β ω : ℝ))
    (hFdb : ∀ᵐ ω ∂P, ω ∈ B → a ω < β ω →
      ∫ s in (a ω : ℝ)..(β ω : ℝ), |f (Y s.toNNReal ω)| ≤ Fd ω) :
    0 ≤ ∫ ω, B.indicator (fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (β ω)) ω ∂P := by
  classical
  have : IsProbabilityMeasure P := hW.1
  have hrc := hW.2.1.1
  have hZ := Zmeas_of τ ζ Y b σ hY
  have ham := meas_of_stop 𝔽 a ha
  obtain ⟨U, K, hUo, hKc, hUK, hKU, hKO, hcov⟩ := exhaust hO
  have hUmono : Monotone U := monotone_nat_of_le_succ fun n => (hUK n).trans (hKU n)
  obtain ⟨aB, haB⟩ : ∃ aB : Ω → ℝ≥0∞,
      aB = fun ω => if ω ∈ B then (a ω : ℝ≥0∞) else ⊤ := ⟨_, rfl⟩
  have haB1 : ∀ ω ∈ B, aB ω = a ω := fun ω hω => by rw [haB]; simp [hω]
  have haB2 : ∀ ω ∉ B, aB ω = ⊤ := fun ω hω => by rw [haB]; simp [hω]
  have haBst : IsStoppingTime 𝔽 (fun ω => (aB ω : WithTop ℝ≥0)) := by
    rw [haB]; exact restrict_stop 𝔽 a ha B hB
  have hτaB : ∀ ω, τ ω ≤ aB ω := fun ω => by
    by_cases hω : ω ∈ B
    · rw [haB1 ω hω]; exact hτa ω hω
    · rw [haB2 ω hω]; exact le_top
  obtain ⟨e, he⟩ : ∃ e : ℕ → Ω → ℝ≥0∞,
      e = fun n ω => exitAfter (fun s => Y s ω) (aB ω) (U n) := ⟨_, rfl⟩
  have hest : ∀ n, IsStoppingTime 𝔽 (fun ω => (e n ω : WithTop ℝ≥0)) := fun n => by
    rw [he]
    exact exitAfter_isStoppingTime 𝔽 hrc τ Y hY.1 hY.2.1 aB haBst hτaB (U n) (Or.inl (hUo n))
  have he_ge : ∀ n ω, aB ω ≤ e n ω := fun n ω => by rw [he]; exact le_exitAfter _ _ _
  obtain ⟨bn, hbn⟩ : ∃ bn : ℕ → Ω → ℝ≥0,
      bn = fun n ω => (min (e n ω) (β ω : ℝ≥0∞)).toNNReal := ⟨_, rfl⟩
  have hbst : ∀ n, IsStoppingTime 𝔽 (fun ω => ((bn n ω : ℝ≥0) : WithTop ℝ≥0)) := fun n => by
    rw [hbn]; exact min_stop 𝔽 (e n) (hest n) β hβ
  have hbn_coe : ∀ n ω, ((bn n ω : ℝ≥0) : ℝ≥0∞) = min (e n ω) (β ω) := fun n ω => by
    rw [hbn]
    exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hbn_le : ∀ n ω, bn n ω ≤ β ω := fun n ω => by
    have : ((bn n ω : ℝ≥0) : ℝ≥0∞) ≤ β ω := by rw [hbn_coe]; exact min_le_right _ _
    exact_mod_cast this
  have hae : ∀ n ω, (a ω : ℝ≥0∞) ≤ e n ω := fun n ω => by
    by_cases hω : ω ∈ B
    · rw [← haB1 ω hω]; exact he_ge n ω
    · exact le_top.trans (by rw [← haB2 ω hω]; exact he_ge n ω)
  have hbn_ge : ∀ n ω, a ω ≤ bn n ω := fun n ω => by
    have : (a ω : ℝ≥0∞) ≤ bn n ω := by
      rw [hbn_coe]; exact le_min (hae n ω) (by exact_mod_cast haβ ω)
    exact_mod_cast this
  have hSm : StronglyMeasurable[ha.measurableSpace] (B.indicator (fun ω => Y (a ω) ω)) :=
    stoppedValue_stronglyMeasurable 𝔽 hrc τ Y hY.1 hY.2.1 a ha B hB hτa
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℕ → Set Ω, Bn = fun n => B ∩ {ω | Y (a ω) ω ∈ U n} := ⟨_, rfl⟩
  have hBnB : ∀ n, Bn n ⊆ B := fun n => by rw [hBn]; exact Set.inter_subset_left
  have hBnY : ∀ n, ∀ ω ∈ Bn n, Y (a ω) ω ∈ U n := fun n ω hω => by
    rw [hBn] at hω; exact hω.2
  have hBnm : ∀ n, MeasurableSet[ha.measurableSpace] (Bn n) := fun n => by
    have h1 : MeasurableSet[ha.measurableSpace]
        (B ∩ (B.indicator (fun ω => Y (a ω) ω)) ⁻¹' (U n)) :=
      hB.inter (hSm.measurable (hUo n).measurableSet)
    convert h1 using 1
    rw [hBn]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [Set.indicator_of_mem h1]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [Set.indicator_of_mem h1] at h2⟩
  have hBnm' : ∀ n, MeasurableSet (Bn n) := fun n => ha.measurableSpace_le _ (hBnm n)
  have hpc : ∀ ω ∈ B, ∀ y : ℝ≥0, ContinuousOn (fun s => Y s ω) (Set.Icc (a ω) y) :=
    fun ω hω y => (hY.1 ω).mono fun s hs => (hτa ω hω).trans (by exact_mod_cast hs.1)
  have hinK : ∀ n, ∀ ω ∈ Bn n, ∀ s ∈ Set.Icc (a ω) (bn n ω), Y s ω ∈ K n := by
    intro n ω hω s hs
    have hωB := hBnB n hω
    have hint : ∀ s, a ω < s → s < bn n ω → Y s ω ∈ U n := by
      intro s h1 h2
      have h2' : (s : ℝ≥0∞) < e n ω := by
        have : (s : ℝ≥0∞) < bn n ω := by exact_mod_cast h2
        rw [hbn_coe] at this; exact lt_of_lt_of_le this (min_le_left _ _)
      rw [he] at h2'
      exact mem_of_lt_exitAfter (by rw [haB1 ω hωB]; exact_mod_cast h1) h2'
    rcases hs.1.lt_or_eq with h1 | h1
    · rcases hs.2.lt_or_eq with h2 | h2
      · exact hUK n (hint s h1 h2)
      · have h1' : a ω < bn n ω := h2 ▸ h1
        rw [h2]
        have := mem_closure_right h1' (hpc ω hωB _) hint
        exact (hKc n).isClosed.closure_subset_iff.2 (hUK n) this
    · rw [← h1]; exact hUK n (hBnY n ω hω)
  have hS1 : ∀ n, 0 ≤ ∫ ω, (Bn n).indicator
      (fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (bn n ω)) ω ∂P :=
    fun n => S1 hW b σ hbσ τ ζ Y hY O hO V f hV hf ρ happrox a (bn n) ha (hbst n) (hbn_ge n) T
      (fun ω => (hbn_le n ω).trans (hβT ω)) (Bn n) (hBnm n) (fun ω hω => hτa ω (hBnB n hω))
      (K n) (hKc n) (hKO n) (fun ω hω s h1 h2 => hinK n ω hω s ⟨h1, h2⟩)
  refine nonneg_of_tendsto P _ _ (fun ω => Real.exp (|ρ| * T) * (2 * |Gd ω| + |Fd ω|))
    ?_ ?_ ?_ ?_ hS1
  · intro n
    refine (GmeasO τ Y hZ ρ O hO V f hV hf a (bn n) ham (meas_of_stop 𝔽 _ (hbst n))
      (hbn_ge n) (Bn n) (hBnm' n) (fun ω hω => hτa ω (hBnB n hω)) fun ω hω _ =>
        ⟨fun s hs => subset_closure (hKO n (hinK n ω hω s hs)),
         fun s h1 h2 => hKO n (hinK n ω hω s ⟨h1.le, h2.le⟩)⟩).aestronglyMeasurable
  · exact ((hGd.abs.const_mul 2).add hFd.abs).const_mul _
  · intro n
    filter_upwards [hdom, hfii, hFdb] with ω hd hi hF
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ Bn n
    · rw [Set.indicator_of_mem hω]
      have hωB := hBnB n hω
      have := dombound ρ V f (fun s => Y s ω) (a ω) (a ω) (bn n ω) (β ω) T le_rfl
        (hbn_ge n ω) (hbn_le n ω) (hβT ω) (Gd ω)
        (fun h s h1 h2 => hd hωB h s h1 h2) (fun h => hi hωB h)
      refine this.trans ?_
      gcongr
      rcases (haβ ω).lt_or_eq with h | h
      · exact (hF hωB h).trans (le_abs_self _)
      · rw [h, intervalIntegral.integral_same]; exact abs_nonneg _
    · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
  · filter_upwards [hfii] with ω hi
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB]
      rcases (haβ ω).lt_or_eq with hlt | heq
      · obtain ⟨N, hN⟩ := hcov _ (hstart ω hωB hlt)
        have hev : ∀ᶠ n in atTop, (Bn n).indicator
            (fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (bn n ω)) ω
            = Gp ρ V f (fun s => Y s ω) (a ω) (bn n ω) := by
          filter_upwards [eventually_ge_atTop N] with n hn
          refine Set.indicator_of_mem ?_ _
          rw [hBn]; exact ⟨hωB, hUmono hn hN⟩
        refine Tendsto.congr' (EventuallyEq.symm hev) ?_
        have hbt : Tendsto (fun n => bn n ω) atTop (𝓝 (β ω)) := by
          refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht =>
            Eventually.of_forall fun n => lt_of_le_of_lt (hbn_le n ω) ht⟩
          obtain ⟨t', ht1, ht2⟩ := exists_between (max_lt ht hlt)
          have hcomp : IsCompact ((fun s => Y s ω) '' Set.Icc (a ω) t') :=
            isCompact_Icc.image_of_continuousOn (hpc ω hωB t')
          have hsubO : (fun s => Y s ω) '' Set.Icc (a ω) t' ⊆ O := by
            rintro _ ⟨s, hs, rfl⟩
            rcases hs.1.lt_or_eq with h1 | h1
            · exact hpath ω hωB s h1 (lt_of_le_of_lt hs.2 ht2)
            · rw [← h1]; exact hstart ω hωB hlt
          obtain ⟨M, hM⟩ := exhaust_compact U K hUo hUK hKU hcov hcomp hsubO
          filter_upwards [eventually_ge_atTop M] with n hn
          have het : (t' : ℝ≥0∞) ≤ e n ω := by
            rw [he]
            refine le_iInf₂ fun s hs => ?_
            by_contra hst
            push Not at hst
            have hs1 : a ω < s := by
              have := hs.1; rw [haB1 ω hωB] at this; exact_mod_cast this
            have hst' : s ≤ t' := by exact_mod_cast hst.le
            exact hs.2 (hUmono hn (hM ⟨s, ⟨hs1.le, hst'⟩, rfl⟩))
          have h3 : (t' : ℝ≥0∞) ≤ bn n ω := by
            rw [hbn_coe]; exact le_min het (by exact_mod_cast ht2.le)
          have h4 : t' ≤ bn n ω := by exact_mod_cast h3
          exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) ht1) h4
        have hpO : ∀ s ∈ Set.Icc (a ω) (β ω), Y s ω ∈ closure O := by
          intro s hs
          rcases hs.1.lt_or_eq with h1 | h1
          · rcases hs.2.lt_or_eq with h2 | h2
            · exact subset_closure (hpath ω hωB s h1 h2)
            · rw [h2]; exact mem_closure_right hlt (hpc ω hωB _) (hpath ω hωB)
          · rw [← h1]; exact subset_closure (hstart ω hωB hlt)
        exact ptconv ρ V f O hV _ (a ω) (β ω) (hpc ω hωB _) hpO
          (expint ρ _ _ _ (hi hωB hlt)) (fun _ => a ω) (fun n => bn n ω) (a ω) (β ω)
          (fun _ => le_rfl) (fun n => hbn_ge n ω) (fun n => hbn_le n ω) tendsto_const_nhds hbt
      · have hb : ∀ n, bn n ω = a ω := fun n =>
          le_antisymm (heq ▸ hbn_le n ω) (hbn_ge n ω)
        have h0 : ∀ n, (Bn n).indicator
            (fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (bn n ω)) ω = 0 := fun n => by
          simp only [Set.indicator_apply]
          split_ifs
          · rw [hb n, Gp_self]
          · rfl
        have hl : Gp ρ V f (fun s => Y s ω) (a ω) (β ω) = 0 := by rw [← heq, Gp_self]
        rw [hl]
        simp only [h0]
        exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem hωB]
      have h0 : ∀ n, (Bn n).indicator
          (fun ω => Gp ρ V f (fun s => Y s ω) (a ω) (bn n ω)) ω = 0 := fun n =>
        Set.indicator_of_notMem (fun h => hωB (hBnB n h)) _
      simp only [h0]
      exact tendsto_const_nhds

end IG.Piece

namespace IG

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))

theorem piece_ineq (hW : IsBrownianBasis P 𝔽 W)
    (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Y : ℝ≥0 → Ω → State d)
    (hY : SolvesFrom P 𝔽 W b σ τ ζ Y)
    (O : Set (State d)) (hO : IsOpen O) (V f : State d → ℝ)
    (hV : ContinuousOn V (closure O)) (hf : ContinuousOn f O) (ρ : ℝ)
    (happrox : ∀ K : Set (State d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
        ∀ y ∈ K, |u y - V y| ≤ ε ∧ generator b σ u y - ρ * u y + f y ≤ ε)
    (α β : Ω → ℝ≥0)
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (hαβ : ∀ ω, α ω ≤ β ω) (T : ℝ≥0) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A)
    (hτα : ∀ ω ∈ A, τ ω ≤ α ω)
    (hpath : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω < s → s < β ω → Y s ω ∈ O)
    (Gd : Ω → ℝ) (hGd : Integrable Gd P)
    (hdom : ∀ᵐ ω ∂P, ω ∈ A → α ω < β ω →
      ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → |V (Y s ω)| ≤ Gd ω)
    (hfii : ∀ᵐ ω ∂P, ω ∈ A →
      IntervalIntegrable (fun s : ℝ => f (Y s.toNNReal ω)) MeasureTheory.volume
        (α ω : ℝ) (β ω : ℝ))
    (hfint : Integrable (fun ω => A.indicator
      (fun ω => ∫ s in (α ω : ℝ)..(β ω : ℝ), |f (Y s.toNNReal ω)|) ω) P) :
    0 ≤ ∫ ω, A.indicator (fun ω =>
        Real.exp (-ρ * α ω) * V (Y (α ω) ω) - Real.exp (-ρ * β ω) * V (Y (β ω) ω)
        - ∫ s in (α ω : ℝ)..(β ω : ℝ), Real.exp (-ρ * s) * f (Y s.toNNReal ω)) ω ∂P := by
  classical
  have : IsProbabilityMeasure P := hW.1
  have hrc := hW.2.1.1
  have hZ := Piece.Zmeas_of τ ζ Y b σ hY
  have hαm := Piece.meas_of_stop 𝔽 α hα
  have hAm : MeasurableSet A := hα.measurableSpace_le _ hA
  obtain ⟨U, K, hUo, hKc, hUK, hKU, hKO, hcov⟩ := Piece.exhaust hO
  have hKmono : Monotone K := monotone_nat_of_le_succ fun n => (hKU n).trans (hUK (n + 1))
  obtain ⟨aA, haA⟩ : ∃ aA : Ω → ℝ≥0∞,
      aA = fun ω => if ω ∈ A then (α ω : ℝ≥0∞) else ⊤ := ⟨_, rfl⟩
  have haA1 : ∀ ω ∈ A, aA ω = α ω := fun ω hω => by rw [haA]; simp [hω]
  have haA2 : ∀ ω ∉ A, aA ω = ⊤ := fun ω hω => by rw [haA]; simp [hω]
  have haAst : IsStoppingTime 𝔽 (fun ω => (aA ω : WithTop ℝ≥0)) := by
    rw [haA]; exact Piece.restrict_stop 𝔽 α hα A hA
  have hτaA : ∀ ω, τ ω ≤ aA ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [haA1 ω hω]; exact hτα ω hω
    · rw [haA2 ω hω]; exact le_top
  obtain ⟨e, he⟩ : ∃ e : ℕ → Ω → ℝ≥0∞,
      e = fun n ω => exitAfter (fun s => Y s ω) (aA ω) (K n)ᶜ := ⟨_, rfl⟩
  have hest : ∀ n, IsStoppingTime 𝔽 (fun ω => (e n ω : WithTop ℝ≥0)) := fun n => by
    rw [he]
    exact exitAfter_isStoppingTime 𝔽 hrc τ Y hY.1 hY.2.1 aA haAst hτaA (K n)ᶜ
      (Or.inl (hKc n).isClosed.isOpen_compl)
  have he_ge : ∀ n ω, aA ω ≤ e n ω := fun n ω => by rw [he]; exact le_exitAfter _ _ _
  obtain ⟨an, hann⟩ : ∃ an : ℕ → Ω → ℝ≥0,
      an = fun n ω => (min (e n ω) (β ω : ℝ≥0∞)).toNNReal := ⟨_, rfl⟩
  have hast : ∀ n, IsStoppingTime 𝔽 (fun ω => ((an n ω : ℝ≥0) : WithTop ℝ≥0)) := fun n => by
    rw [hann]; exact Piece.min_stop 𝔽 (e n) (hest n) β hβ
  have han_coe : ∀ n ω, ((an n ω : ℝ≥0) : ℝ≥0∞) = min (e n ω) (β ω) := fun n ω => by
    rw [hann]
    exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have han_le : ∀ n ω, an n ω ≤ β ω := fun n ω => by
    have : ((an n ω : ℝ≥0) : ℝ≥0∞) ≤ β ω := by rw [han_coe]; exact min_le_right _ _
    exact_mod_cast this
  have hαe : ∀ n ω, (α ω : ℝ≥0∞) ≤ e n ω := fun n ω => by
    by_cases hω : ω ∈ A
    · rw [← haA1 ω hω]; exact he_ge n ω
    · exact le_top.trans (by rw [← haA2 ω hω]; exact he_ge n ω)
  have han_ge : ∀ n ω, α ω ≤ an n ω := fun n ω => by
    have : (α ω : ℝ≥0∞) ≤ an n ω := by
      rw [han_coe]; exact le_min (hαe n ω) (by exact_mod_cast hαβ ω)
    exact_mod_cast this
  have hAn : ∀ n, MeasurableSet[(hast n).measurableSpace] A := fun n =>
    hα.measurableSpace_mono (hast n) (fun ω => WithTop.coe_le_coe.2 (han_ge n ω)) _ hA
  have hpc : ∀ ω ∈ A, ∀ x y : ℝ≥0, α ω ≤ x → ContinuousOn (fun s => Y s ω) (Set.Icc x y) :=
    fun ω hω x y hx => (hY.1 ω).mono fun s hs =>
      (hτα ω hω).trans (by exact_mod_cast hx.trans hs.1)
  have hstart : ∀ n, ∀ ω ∈ A, an n ω < β ω → Y (an n ω) ω ∈ O := by
    intro n ω hω h
    have h1 : ((an n ω : ℝ≥0) : ℝ≥0∞) < β ω := by exact_mod_cast h
    rw [han_coe] at h1
    have hlt : e n ω < β ω := by
      rcases min_lt_iff.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (lt_irrefl _)
    have hfin : exitAfter (fun s => Y s ω) (aA ω) (K n)ᶜ < ⊤ := by
      have := lt_of_lt_of_le hlt le_top; rw [he] at this; exact this
    have hcont : ContinuousOn (fun s => Y s ω) {s : ℝ≥0 | aA ω ≤ (s : ℝ≥0∞)} :=
      (hY.1 ω).mono fun s hs => (hτaA ω).trans hs
    have hne := not_mem_exitAfter (hKc n).isClosed.isOpen_compl hcont hfin
    have han' : an n ω = (exitAfter (fun s => Y s ω) (aA ω) (K n)ᶜ).toNNReal := by
      have : an n ω = (e n ω).toNNReal := by rw [hann]; simp only [min_eq_left hlt.le]
      rw [this, he]
    rw [han']
    exact hKO n (by simpa using hne)
  have hpO : ∀ n, ∀ ω ∈ A, an n ω < β ω → ∀ s ∈ Set.Icc (an n ω) (β ω), Y s ω ∈ closure O := by
    intro n ω hω hlt s hs
    rcases hs.1.lt_or_eq with h1 | h1
    · rcases hs.2.lt_or_eq with h2 | h2
      · exact subset_closure (hpath ω hω s ((han_ge n ω).trans_lt h1) h2)
      · rw [h2]
        exact Piece.mem_closure_right hlt (hpc ω hω _ _ (han_ge n ω))
          fun s h1 h2 => hpath ω hω s ((han_ge n ω).trans_lt h1) h2
    · rw [← h1]; exact subset_closure (hstart n ω hω hlt)
  set Fd : Ω → ℝ := A.indicator
    (fun ω => ∫ s in (α ω : ℝ)..(β ω : ℝ), |f (Y s.toNNReal ω)|) with hFd
  have hS2 : ∀ n, 0 ≤ ∫ ω, A.indicator
      (fun ω => Piece.Gp ρ V f (fun s => Y s ω) (an n ω) (β ω)) ω ∂P := by
    intro n
    refine Piece.S2 hW b σ hbσ τ ζ Y hY O hO V f hV hf ρ happrox (an n) β (hast n) hβ
      (han_le n) T hβT A (hAn n) (fun ω hω => (hτα ω hω).trans (by exact_mod_cast han_ge n ω))
      (hstart n) (fun ω hω s h1 h2 => hpath ω hω s ((han_ge n ω).trans_lt h1) h2)
      Gd Fd hGd hfint ?_ ?_ ?_
    · filter_upwards [hdom] with ω hd
      intro hω h s h1 h2
      exact hd hω (lt_of_le_of_lt (han_ge n ω) h) s ((han_ge n ω).trans h1) h2
    · filter_upwards [hfii] with ω hi
      intro hω _
      refine (hi hω).mono_set (Set.uIcc_subset_uIcc ?_ Set.right_mem_uIcc)
      rw [Set.uIcc_of_le (by exact_mod_cast hαβ ω)]
      exact ⟨by exact_mod_cast han_ge n ω, by exact_mod_cast han_le n ω⟩
    · filter_upwards [hfii] with ω hi
      intro hω _
      rw [hFd, Set.indicator_of_mem hω]
      exact intervalIntegral.integral_mono_interval (by exact_mod_cast han_ge n ω)
        (by exact_mod_cast han_le n ω) le_rfl
        (Eventually.of_forall fun s => abs_nonneg _) (hi hω).abs
  suffices h : 0 ≤ ∫ ω, A.indicator
      (fun ω => Piece.Gp ρ V f (fun s => Y s ω) (α ω) (β ω)) ω ∂P by exact h
  refine Piece.nonneg_of_tendsto P _ _ (fun ω => Real.exp (|ρ| * T) * (2 * |Gd ω| + |Fd ω|))
    ?_ ?_ ?_ ?_ hS2
  · intro n
    refine (Piece.GmeasO τ Y hZ ρ O hO V f hV hf (an n) β (Piece.meas_of_stop 𝔽 _ (hast n))
      (Piece.meas_of_stop 𝔽 β hβ) (han_le n) A hAm
      (fun ω hω => (hτα ω hω).trans (by exact_mod_cast han_ge n ω))
      fun ω hω hlt => ⟨hpO n ω hω hlt, fun s h1 h2 =>
        hpath ω hω s ((han_ge n ω).trans_lt h1) h2⟩).aestronglyMeasurable
  · exact ((hGd.abs.const_mul 2).add hfint.abs).const_mul _
  · intro n
    filter_upwards [hdom, hfii] with ω hd hi
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have := Piece.dombound ρ V f (fun s => Y s ω) (α ω) (an n ω) (β ω) (β ω) T (han_ge n ω)
        (han_le n ω) le_rfl (hβT ω) (Gd ω) (fun h s h1 h2 => hd hω h s h1 h2)
        (fun _ => hi hω)
      refine this.trans ?_
      gcongr
      rw [hFd, Set.indicator_of_mem hω]
      exact le_abs_self _
    · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
  · filter_upwards [hfii] with ω hi
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      rcases (hαβ ω).lt_or_eq with hlt | heq
      · have hat : Tendsto (fun n => an n ω) atTop (𝓝 (α ω)) := by
          refine tendsto_order.2 ⟨fun t ht =>
            Eventually.of_forall fun n => lt_of_lt_of_le ht (han_ge n ω), fun t ht => ?_⟩
          obtain ⟨t', ht1, ht2⟩ := exists_between (lt_min ht hlt)
          have hYt : Y t' ω ∈ O := hpath ω hω t' ht1 (lt_of_lt_of_le ht2 (min_le_right _ _))
          obtain ⟨N, hN⟩ := hcov _ hYt
          filter_upwards [eventually_ge_atTop N] with n hn
          have het : e n ω ≤ t' := by
            rw [he]
            refine exitAfter_le ?_ ?_
            · rw [haA1 ω hω]; exact_mod_cast ht1
            · exact fun h => h (hKmono hn (hUK N hN))
          have h3 : ((an n ω : ℝ≥0) : ℝ≥0∞) ≤ t' := by
            rw [han_coe]; exact (min_le_left _ _).trans het
          have h4 : an n ω ≤ t' := by exact_mod_cast h3
          exact lt_of_le_of_lt h4 (lt_of_lt_of_le ht2 (min_le_left _ _))
        have hpO' : ∀ s ∈ Set.Icc (α ω) (β ω), Y s ω ∈ closure O := by
          intro s hs
          rcases hs.1.lt_or_eq with h1 | h1
          · rcases hs.2.lt_or_eq with h2 | h2
            · exact subset_closure (hpath ω hω s h1 h2)
            · rw [h2]
              exact Piece.mem_closure_right hlt (hpc ω hω _ _ le_rfl) (hpath ω hω)
          · rw [← h1]
            exact Piece.mem_closure_left hlt (hpc ω hω _ _ le_rfl) (hpath ω hω)
        exact Piece.ptconv ρ V f O hV _ (α ω) (β ω) (hpc ω hω _ _ le_rfl) hpO'
          (Piece.expint ρ _ _ _ (hi hω)) (fun n => an n ω) (fun _ => β ω) (α ω) (β ω)
          (fun n => han_ge n ω) (fun n => han_le n ω) (fun _ => le_rfl) hat tendsto_const_nhds
      · have ha : ∀ n, an n ω = α ω := fun n =>
          le_antisymm (heq ▸ han_le n ω) (han_ge n ω)
        simp only [ha]
        exact tendsto_const_nhds
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

end IG
end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

def pA (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d) (n : ℕ)
    (T : ℝ≥0) : Prop :=
  alive G x π y n ∧ (stage G x π y n).time < (T : ℝ≥0∞)

noncomputable def aT (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
    (n : ℕ) (T : ℝ≥0) : ℝ≥0 :=
  (min (stage G x π y n).time (T : ℝ≥0∞)).toNNReal

noncomputable def bT (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
    (n : ℕ) (T : ℝ≥0) : ℝ≥0 :=
  (min (min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS) (T : ℝ≥0∞)).toNNReal

noncomputable def pieceVal (G : Game d k) (x : State d) (π : Profile G)
    (y : ℕ → ℝ≥0 → State d) (Vf f : State d → ℝ) (ρ : ℝ) (n : ℕ) (T : ℝ≥0) : ℝ :=
  haveI := Classical.propDecidable (pA G x π y n T)
  if pA G x π y n T then
    (Real.exp (-ρ * aT G x π y n T) * Vf (y n (aT G x π y n T))
      - Real.exp (-ρ * bT G x π y n T) * Vf (y n (bT G x π y n T))
      - ∫ s in (aT G x π y n T : ℝ)..(bT G x π y n T : ℝ),
          Real.exp (-ρ * s) * f (y n s.toNNReal))
  else 0

variable (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))

namespace GameP

section Pathwise

variable {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d} {n : ℕ}
  {T : ℝ≥0}

noncomputable def al (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
    (n : ℕ) (T : ℝ≥0) : ℝ≥0 :=
  (min (aliveTime G x π y n) (T : ℝ≥0∞)).toNNReal

noncomputable def be (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
    (n : ℕ) (T : ℝ≥0) : ℝ≥0 :=
  (min (pieceEnd G x π y n) (T : ℝ≥0∞)).toNNReal

lemma aliveTime_of_alive (h : alive G x π y n) :
    aliveTime G x π y n = (stage G x π y n).time := by
  unfold aliveTime; rw [if_pos h]

lemma aliveTime_of_not (h : ¬ alive G x π y n) : aliveTime G x π y n = ⊤ := by
  unfold aliveTime; rw [if_neg h]

lemma pieceEnd_of_alive (h : alive G x π y n) :
    pieceEnd G x π y n = min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS := by
  unfold pieceEnd; rw [if_pos h]

lemma pieceEnd_of_not (h : ¬ alive G x π y n) : pieceEnd G x π y n = ⊤ := by
  unfold pieceEnd; rw [if_neg h]

lemma aliveTime_le_pieceEnd : aliveTime G x π y n ≤ pieceEnd G x π y n := by
  by_cases h : alive G x π y n
  · rw [aliveTime_of_alive h, pieceEnd_of_alive h]
    exact le_min (time_le_succ G x π y n) (by rw [exitS_succ]; exact le_exitAfter _ _ _)
  · rw [aliveTime_of_not h, pieceEnd_of_not h]

lemma pA_iff : pA G x π y n T ↔ aliveTime G x π y n < (T : ℝ≥0∞) := by
  constructor
  · rintro ⟨h1, h2⟩; rw [aliveTime_of_alive h1]; exact h2
  · intro h
    by_cases ha : alive G x π y n
    · exact ⟨ha, by rwa [aliveTime_of_alive ha] at h⟩
    · rw [aliveTime_of_not ha] at h; exact absurd h (not_lt.2 le_top)

lemma coe_al : ((al G x π y n T : ℝ≥0) : ℝ≥0∞) = min (aliveTime G x π y n) (T : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

lemma coe_be : ((be G x π y n T : ℝ≥0) : ℝ≥0∞) = min (pieceEnd G x π y n) (T : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

lemma al_le_be : al G x π y n T ≤ be G x π y n T := by
  have h : ((al G x π y n T : ℝ≥0) : ℝ≥0∞) ≤ be G x π y n T := by
    rw [coe_al, coe_be]; exact min_le_min_right _ aliveTime_le_pieceEnd
  exact_mod_cast h

lemma be_le_T : be G x π y n T ≤ T := by
  have h : ((be G x π y n T : ℝ≥0) : ℝ≥0∞) ≤ T := by rw [coe_be]; exact min_le_right _ _
  exact_mod_cast h

lemma coe_al_of_pA (h : pA G x π y n T) :
    ((al G x π y n T : ℝ≥0) : ℝ≥0∞) = (stage G x π y n).time := by
  rw [coe_al, aliveTime_of_alive h.1, min_eq_left h.2.le]

lemma aT_of_pA (h : pA G x π y n T) : aT G x π y n T = al G x π y n T := by
  unfold aT al; rw [aliveTime_of_alive h.1]

lemma bT_of_pA (h : pA G x π y n T) : bT G x π y n T = be G x π y n T := by
  unfold bT be; rw [pieceEnd_of_alive h.1]

lemma coe_be_le (h : pA G x π y n T) : ((be G x π y n T : ℝ≥0) : ℝ≥0∞) ≤
    min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS := by
  rw [coe_be, pieceEnd_of_alive h.1]; exact min_le_left _ _

lemma path_mem (h : pA G x π y n T) {s : ℝ≥0} (h1 : al G x π y n T < s)
    (h2 : s < be G x π y n T) :
    y n s ∈ π.C .one ∧ y n s ∈ π.C .two ∧ y n s ∈ G.S := by
  have h1' : (stage G x π y n).time < (s : ℝ≥0∞) := by
    rw [← coe_al_of_pA h]; exact_mod_cast h1
  have h2' : (s : ℝ≥0∞) < min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS :=
    lt_of_lt_of_le (by exact_mod_cast h2) (coe_be_le h)
  rw [lt_min_iff, time_succ, lt_min_iff, exitS_succ] at h2'
  rw [← path_eq_y G x π y n s h1'.le]
  exact ⟨mem_of_lt_exitAfter h1' h2'.1.1, mem_of_lt_exitAfter h1' h2'.1.2,
    mem_of_lt_exitAfter h1' h2'.2⟩

lemma time_le_exitTime {j : ℕ} (h : alive G x π y j) :
    (stage G x π y j).time ≤ exitTime G x π y := by
  unfold exitTime
  split_ifs with hk
  · exact le_trans (h j le_rfl).le (le_iSup (fun l => (stage G x π y l).exitS) j)
  · have hm : j ≤ (kbar G x π y).toNat := by
      have h1 := (alive_iff G x π y j).1 h
      have h2 : (j : ℕ∞) ≤ ((kbar G x π y).toNat : ℕ∞) := by rwa [ENat.natCast_toNat hk]
      exact_mod_cast h2
    rw [exitS_succ]
    exact le_trans (time_mono G x π y hm) (le_exitAfter _ _ _)

lemma be_le_exitTime (h : pA G x π y n T) :
    ((be G x π y n T : ℝ≥0) : ℝ≥0∞) ≤ exitTime G x π y := by
  refine le_trans (coe_be_le h) ?_
  by_cases h1 : alive G x π y (n + 1)
  · exact le_trans (min_le_left _ _) (time_le_exitTime h1)
  · have hk : kbar G x π y = n := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        have h3 := Order.add_one_le_of_lt hlt
        exact h1 ((alive_iff G x π y (n + 1)).2 (by exact_mod_cast h3))
      · exact (alive_iff G x π y n).1 h.1
    unfold exitTime
    rw [if_neg (by rw [hk]; exact ENat.natCast_ne_top n), hk, ENat.toNat_natCast]
    exact min_le_right _ _

lemma ctrl_eq_of (h : pA G x π y n T) {s : ℝ≥0} (h1 : al G x π y n T < s)
    (h2 : s < be G x π y n T) :
    ctrl G x π y s = y n s ∧ (s : ℝ≥0∞) ≤ exitTime G x π y := by
  have h1' : (stage G x π y n).time ≤ (s : ℝ≥0∞) := by
    rw [← coe_al_of_pA h]; exact_mod_cast h1.le
  have h2' : (s : ℝ≥0∞) < (be G x π y n T : ℝ≥0∞) := by exact_mod_cast h2
  exact ⟨ctrl_eq G x π y n s ((alive_iff G x π y n).1 h.1) h1'
      (fun _ => lt_of_lt_of_le h2' (le_trans (coe_be_le h) (min_le_left _ _))),
    le_trans h2'.le (be_le_exitTime h)⟩

end Pathwise

section Meas

lemma meas_of_ist {𝔽 : Filtration ℝ≥0 m} {σ : Ω → ℝ≥0∞}
    (h : IsStoppingTime 𝔽 (fun ω => (σ ω : WithTop ℝ≥0))) : Measurable σ := by
  refine measurable_of_Iic fun r => ?_
  induction r using ENNReal.recTopCoe with
  | top => simp
  | coe r => exact 𝔽.le r _ (h r)

lemma meas_nnreal_of_ist {𝔽 : Filtration ℝ≥0 m} {α : Ω → ℝ≥0}
    (h : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0))) : Measurable α := by
  have h1 : Measurable (fun ω => ((α ω : ℝ≥0) : ℝ≥0∞)) :=
    meas_of_ist (σ := fun ω => ((α ω : ℝ≥0) : ℝ≥0∞)) h
  have h2 := ENNReal.measurable_toNNReal.comp h1
  simpa [Function.comp_def] using h2

lemma qN_ge (r : ℝ) (N : ℕ) : r.toNNReal ≤ ((⌈r * 2 ^ N⌉₊ : ℝ≥0) / 2 ^ N : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma qN_tendsto (r : ℝ) :
    Tendsto (fun N : ℕ => ((⌈r * 2 ^ N⌉₊ : ℝ≥0) / 2 ^ N : ℝ≥0)) atTop (𝓝 r.toNNReal) := by
  rw [← NNReal.tendsto_coe]
  rcases le_or_gt r 0 with hr | hr
  · have h0 : ∀ N : ℕ, (((⌈r * 2 ^ N⌉₊ : ℝ≥0) / 2 ^ N : ℝ≥0) : ℝ) = 0 := by
      intro N
      rw [Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hr (by positivity))]
      simp
    simp only [h0, Real.toNNReal_of_nonpos hr, NNReal.coe_zero]
    exact tendsto_const_nhds
  · rw [Real.coe_toNNReal _ hr.le]
    have hlo : ∀ N : ℕ, r ≤ (((⌈r * 2 ^ N⌉₊ : ℝ≥0) / 2 ^ N : ℝ≥0) : ℝ) := by
      intro N; push_cast; rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
    have hhi : ∀ N : ℕ, (((⌈r * 2 ^ N⌉₊ : ℝ≥0) / 2 ^ N : ℝ≥0) : ℝ) ≤ r + (1 / 2) ^ N := by
      intro N; push_cast; rw [div_le_iff₀ (by positivity)]
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ r * 2 ^ N by positivity)
      have h2 : (1 / 2 : ℝ) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
      rw [add_mul, h2]; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlo hhi
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))

lemma jointMeas (τ : Ω → ℝ≥0∞) (Z : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Z s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hadapt : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Z s ω else 0)) :
    Measurable (fun p : ℝ × Ω =>
      if τ p.2 ≤ (p.1.toNNReal : ℝ≥0∞) then Z p.1.toNNReal p.2 else 0) := by
  have hF : ∀ N : ℕ, Measurable (fun p : ℝ × Ω =>
      if τ p.2 ≤ (((⌈p.1 * 2 ^ N⌉₊ : ℝ≥0) / 2 ^ N : ℝ≥0) : ℝ≥0∞)
      then Z ((⌈p.1 * 2 ^ N⌉₊ : ℝ≥0) / 2 ^ N) p.2 else 0) := by
    intro N
    let g : ℕ × Ω → State d := fun p =>
      if τ p.2 ≤ (((p.1 : ℝ≥0) / 2 ^ N : ℝ≥0) : ℝ≥0∞) then Z ((p.1 : ℝ≥0) / 2 ^ N) p.2 else 0
    have h1 : Measurable g :=
      measurable_from_prod_countable_right (fun j => hadapt ((j : ℝ≥0) / 2 ^ N))
    let c : ℝ × Ω → ℕ × Ω := fun p => (⌈p.1 * 2 ^ N⌉₊, p.2)
    have hc : Measurable c :=
      ((Nat.measurable_ceil (R := ℝ)).comp (measurable_fst.mul_const ((2 : ℝ) ^ N))).prodMk
        measurable_snd
    have h2 : Measurable (g ∘ c) := h1.comp hc
    exact h2
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨r, ω⟩ := p
  have hq := qN_tendsto r
  have hge := qN_ge r
  by_cases hτ : τ ω ≤ (r.toNNReal : ℝ≥0∞)
  · have hev : ∀ N : ℕ, τ ω ≤ (((⌈r * 2 ^ N⌉₊ : ℝ≥0) / 2 ^ N : ℝ≥0) : ℝ≥0∞) :=
      fun N => le_trans hτ (by exact_mod_cast hge N)
    simp only [hτ, hev, if_true]
    exact ((hcont ω) r.toNNReal hτ).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall hev⟩)
  · simp only [hτ, if_false]
    have hopen : {s : ℝ≥0 | (s : ℝ≥0∞) < τ ω} ∈ 𝓝 r.toNNReal :=
      (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds (not_le.1 hτ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hq hopen] with N hN
    exact (if_neg (not_le.2 hN)).symm

lemma intMeas (τ : Ω → ℝ≥0∞) (Z : ℝ≥0 → Ω → State d)
    (hcont : ∀ ω, ContinuousOn (fun s => Z s ω) {s : ℝ≥0 | τ ω ≤ (s : ℝ≥0∞)})
    (hadapt : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Z s ω else 0))
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b) (A : Set Ω) (hA : MeasurableSet A)
    (hτa : ∀ ω ∈ A, ∀ s : ℝ, a ω < s → τ ω ≤ (s.toNNReal : ℝ≥0∞))
    (Ψ : ℝ × State d → ℝ) (hΨ : Measurable Ψ) :
    Measurable (fun ω => A.indicator
      (fun ω => ∫ s in Set.Ioo (a ω) (b ω), Ψ (s, Z s.toNNReal ω)) ω) := by
  classical
  have hZt := jointMeas τ Z hcont hadapt
  have hS : MeasurableSet {p : ℝ × Ω | a p.2 < p.1 ∧ p.1 < b p.2} :=
    (measurableSet_lt (ha.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (hb.comp measurable_snd))
  have hH : Measurable (fun p : ℝ × Ω => if a p.2 < p.1 ∧ p.1 < b p.2 then
      Ψ (p.1, if τ p.2 ≤ (p.1.toNNReal : ℝ≥0∞) then Z p.1.toNNReal p.2 else 0) else 0) :=
    Measurable.ite hS (hΨ.comp (measurable_fst.prodMk hZt)) measurable_const
  have hI : Measurable (fun ω => ∫ s, (if a ω < s ∧ s < b ω then
      Ψ (s, if τ ω ≤ (s.toNNReal : ℝ≥0∞) then Z s.toNNReal ω else 0) else 0)) :=
    (hH.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure ℝ))).measurable
  have heq : (fun ω => A.indicator
      (fun ω => ∫ s in Set.Ioo (a ω) (b ω), Ψ (s, Z s.toNNReal ω)) ω) =
      A.indicator (fun ω => ∫ s, (if a ω < s ∧ s < b ω then
        Ψ (s, if τ ω ≤ (s.toNNReal : ℝ≥0∞) then Z s.toNNReal ω else 0) else 0)) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; funext s
      simp only [Set.indicator, Set.mem_Ioo]
      split_ifs with h h'
      · rfl
      · exact absurd (hτa ω hω s h.1) h'
      · rfl
    · simp only [Set.indicator_of_notMem hω]
  rw [heq]; exact hI.indicator hA

lemma closure_arg {E : Type*} [TopologicalSpace E] (Zp : ℝ≥0 → E) {a b : ℝ≥0} (hab : a < b)
    (hc : ContinuousOn Zp (Set.Icc a b)) (C : Set E) (hC : IsClosed C)
    (hD : ∀ r : ℚ, a < (r : ℝ).toNNReal → (r : ℝ).toNNReal < b → Zp (r : ℝ).toNNReal ∈ C) :
    ∀ s ∈ Set.Icc a b, Zp s ∈ C := by
  intro s hs
  have hdense : DenseRange (fun r : ℚ => (r : ℝ).toNNReal) :=
    (Function.Surjective.denseRange (fun p : ℝ≥0 => ⟨(p : ℝ), Real.toNNReal_coe⟩)).comp
      Rat.denseRange_cast continuous_real_toNNReal
  have h1 : Set.Ioo a b ⊆ closure (Set.Ioo a b ∩ Set.range (fun r : ℚ => (r : ℝ).toNNReal)) :=
    hdense.open_subset_closure_inter isOpen_Ioo
  have h2 : s ∈ closure (Set.Ioo a b ∩ Set.range (fun r : ℚ => (r : ℝ).toNNReal)) := by
    have h3 : Set.Icc a b ⊆
        closure (Set.Ioo a b ∩ Set.range (fun r : ℚ => (r : ℝ).toNNReal)) := by
      rw [← closure_Ioo hab.ne]; exact closure_minimal h1 isClosed_closure
    exact h3 hs
  have h3 : ContinuousWithinAt Zp (Set.Ioo a b ∩ Set.range (fun r : ℚ => (r : ℝ).toNNReal)) s :=
    (hc s hs).mono (fun t ht => Set.Ioo_subset_Icc_self ht.1)
  have h4 := h3.mem_closure_image h2
  refine closure_minimal ?_ hC h4
  rintro _ ⟨t, ⟨ht1, r, rfl⟩, rfl⟩
  exact hD r ht1.1 ht1.2

lemma generator_neg (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (u : State d → ℝ) (y : State d) :
    generator b σ (fun z => -u z) y = -generator b σ u y := by
  have h1 : (fun z => fderiv ℝ (fun z => -u z) z) = fun z => -fderiv ℝ u z :=
    funext fun z => fderiv_neg
  have h2 : fderiv ℝ (fun z => -fderiv ℝ u z) y = -fderiv ℝ (fun z => fderiv ℝ u z) y :=
    fderiv_neg
  have h3 : fderiv ℝ (fun z => -u z) y = -fderiv ℝ u y := fderiv_neg
  unfold generator
  rw [h1, h2, h3]
  simp only [ContinuousLinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

end Meas

section Abstract

noncomputable def dyn (Z : ℝ≥0 → Ω → State d) (V f : State d → ℝ) (ρ : ℝ) (α β : Ω → ℝ≥0)
    (ω : Ω) : ℝ :=
  Real.exp (-ρ * α ω) * V (Z (α ω) ω) - Real.exp (-ρ * β ω) * V (Z (β ω) ω)
    - ∫ s in (α ω : ℝ)..(β ω : ℝ), Real.exp (-ρ * s) * f (Z s.toNNReal ω)

theorem abstract_piece (hW : IsBrownianBasis P 𝔽 W)
    (b : State d → State d) (σ : State d → Matrix (Fin d) (Fin k) ℝ)
    (hbσ : ∃ K : ℝ≥0, LipschitzWith K b ∧ ∀ p q, LipschitzWith K (fun y => σ y p q))
    (τ : Ω → ℝ≥0∞) (ζ : Ω → State d) (Z : ℝ≥0 → Ω → State d)
    (hZ : SolvesFrom P 𝔽 W b σ τ ζ Z)
    (O : Set (State d)) (hO : IsOpen O) (F : Set (State d)) (hF : IsClosed F) (hOF : O ⊆ F)
    (V f : State d → ℝ) (hV : ContinuousOn V F) (c : ℝ) (p : ℕ)
    (hVg : ∀ y ∈ F, |V y| ≤ c * (1 + ‖y‖ ^ p))
    (hf : ContinuousOn f O) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (happrox : ∀ K : Set (State d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
        ∀ y ∈ K, |u y - V y| ≤ ε ∧ generator b σ u y - ρ * u y + f y ≤ ε)
    (α β : Ω → ℝ≥0)
    (hα : IsStoppingTime 𝔽 (fun ω => ((α ω : ℝ≥0) : WithTop ℝ≥0)))
    (hβ : IsStoppingTime 𝔽 (fun ω => ((β ω : ℝ≥0) : WithTop ℝ≥0)))
    (hαβ : ∀ ω, α ω ≤ β ω) (T : ℝ≥0) (hβT : ∀ ω, β ω ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A)
    (hτα : ∀ ω ∈ A, τ ω ≤ α ω)
    (hpath : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω < s → s < β ω → Z s ω ∈ O)
    (hZα : ∀ ω ∈ A, Z (α ω) ω ∈ F)
    (Sn : Ω → ℝ≥0∞) (hSn : ∀ q : ℕ, ∫⁻ ω, Sn ω ^ q ∂P < ⊤)
    (hZb : ∀ ω ∈ A, ∀ s : ℝ≥0, α ω < s → s < β ω → (‖Z s ω‖₊ : ℝ≥0∞) ≤ Sn ω)
    (R : Ω → ℝ≥0∞) (hR : InL1 P R)
    (hRb : ∀ ω ∈ A, ∫⁻ s in Set.Ioo (α ω : ℝ) (β ω : ℝ),
      ENNReal.ofReal |f (Z s.toNNReal ω)| ≤ R ω) :
    Integrable (fun ω => A.indicator (dyn Z V f ρ α β) ω) P ∧
      0 ≤ ∫ ω, A.indicator (dyn Z V f ρ α β) ω ∂P := by
  classical
  have hZ' := hZ
  obtain ⟨hcont, hadapt, -, -⟩ := hZ'
  obtain ⟨hR1, hR2⟩ := hR
  have : IsProbabilityMeasure P := hW.1
  have hrc : ∀ t : ℝ≥0, 𝔽 t = ⨅ s ∈ Set.Ioi t, 𝔽 s := hW.2.1.1
  have hAm : MeasurableSet A := hα.measurableSpace_le _ hA
  have hα0 : Measurable α := meas_nnreal_of_ist hα
  have hβ0 : Measurable β := meas_nnreal_of_ist hβ
  have hαm : Measurable (fun ω => (α ω : ℝ)) := measurable_coe_nnreal_real.comp hα0
  have hβm : Measurable (fun ω => (β ω : ℝ)) := measurable_coe_nnreal_real.comp hβ0
  have hadapt' : ∀ s : ℝ≥0, Measurable (fun ω => if τ ω ≤ (s : ℝ≥0∞) then Z s ω else 0) :=
    fun s => (hadapt s).mono (𝔽.le s) le_rfl
  have hcontI : ∀ ω ∈ A, ContinuousOn (fun s => Z s ω) (Set.Icc (α ω) (β ω)) :=
    fun ω hω => (hcont ω).mono (fun s hs => le_trans (hτα ω hω) (by exact_mod_cast hs.1))
  have hτa : ∀ ω ∈ A, ∀ s : ℝ, (α ω : ℝ) < s → τ ω ≤ (s.toNNReal : ℝ≥0∞) := by
    intro ω hω s hs
    refine le_trans (hτα ω hω) ?_
    have h1 : α ω ≤ s.toNNReal := (Real.lt_toNNReal_iff_coe_lt.2 hs).le
    exact_mod_cast h1
  have hIoo : ∀ ω, ∀ s ∈ Set.Ioo (α ω : ℝ) (β ω : ℝ),
      α ω < s.toNNReal ∧ s.toNNReal < β ω := by
    intro ω s hs
    have hs0 : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1.le
    exact ⟨Real.lt_toNNReal_iff_coe_lt.2 hs.1, (Real.toNNReal_lt_iff_lt_coe hs0).2 hs.2⟩

  let Mq : ℚ → Ω → ℝ≥0∞ := fun r ω =>
    if ω ∈ A ∧ α ω < (r : ℝ).toNNReal ∧ (r : ℝ).toNNReal < β ω then
      (‖(if τ ω ≤ (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) then Z (r : ℝ).toNNReal ω else 0)‖₊ :
        ℝ≥0∞)
    else 0
  have hMq : ∀ r, Measurable (Mq r) := by
    intro r
    have h1 : MeasurableSet {ω | α ω < (r : ℝ).toNNReal} := measurableSet_lt hα0 measurable_const
    have h2 : MeasurableSet {ω | (r : ℝ).toNNReal < β ω} := measurableSet_lt measurable_const hβ0
    have hset : MeasurableSet
        {ω | ω ∈ A ∧ α ω < (r : ℝ).toNNReal ∧ (r : ℝ).toNNReal < β ω} := hAm.inter (h1.inter h2)
    exact Measurable.ite hset (hadapt' _).nnnorm.coe_nnreal_ennreal measurable_const
  have hMq_eq : ∀ (r : ℚ) (ω : Ω), ω ∈ A → α ω < (r : ℝ).toNNReal → (r : ℝ).toNNReal < β ω →
      Mq r ω = ‖Z (r : ℝ).toNNReal ω‖₊ := by
    intro r ω hω h1 h2
    have h3 : τ ω ≤ (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) :=
      le_trans (hτα ω hω) (by exact_mod_cast h1.le)
    simp only [Mq, if_pos (⟨hω, h1, h2⟩ : ω ∈ A ∧ _ ∧ _), if_pos h3]
  let M : Ω → ℝ≥0∞ := fun ω => ⨆ r : ℚ, Mq r ω
  have hM : Measurable M := Measurable.iSup hMq
  have hMS : ∀ ω, M ω ≤ Sn ω := by
    intro ω
    refine iSup_le fun r => ?_
    by_cases h : ω ∈ A ∧ α ω < (r : ℝ).toNNReal ∧ (r : ℝ).toNNReal < β ω
    · rw [hMq_eq r ω h.1 h.2.1 h.2.2]; exact hZb ω h.1 _ h.2.1 h.2.2
    · simp only [Mq, if_neg h]; exact zero_le
  have hMint : ∫⁻ ω, M ω ^ p ∂P < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun ω => pow_le_pow_left₀ zero_le (hMS ω) p) (hSn p)
  have hMfin : ∀ᵐ ω ∂P, M ω < ⊤ := by
    refine ae_lt_top hM (ne_of_lt (lt_of_le_of_lt (lintegral_mono hMS) ?_))
    simpa using hSn 1
  set Gd : Ω → ℝ := fun ω => |c| * (1 + (M ω).toReal ^ p) with hGd_def
  have hGd0 : ∀ ω, 0 ≤ Gd ω := fun ω => mul_nonneg (abs_nonneg c) (by positivity)
  have hGd : Integrable Gd P := by
    have h1 : Integrable (fun ω => (M ω ^ p).toReal) P :=
      integrable_toReal_of_lintegral_ne_top (hM.pow_const p).aemeasurable hMint.ne
    have h2 : Integrable (fun ω => (M ω).toReal ^ p) P := by
      refine h1.congr (Eventually.of_forall fun ω => ?_)
      simp only [ENNReal.toReal_pow]
    exact ((integrable_const 1).add h2).const_mul |c|

  have hboth : ∀ ω ∈ A, α ω < β ω → ∀ (C : Set (State d)), IsClosed C →
      (∀ r : ℚ, α ω < (r : ℝ).toNNReal → (r : ℝ).toNNReal < β ω → Z (r : ℝ).toNNReal ω ∈ C) →
      ∀ s ∈ Set.Icc (α ω) (β ω), Z s ω ∈ C :=
    fun ω hω hlt C hC hD => closure_arg (fun s => Z s ω) hlt (hcontI ω hω) C hC hD
  have hZβ : ∀ ω ∈ A, Z (β ω) ω ∈ F := by
    intro ω hω
    rcases eq_or_lt_of_le (hαβ ω) with h | h
    · rw [← h]; exact hZα ω hω
    · exact hboth ω hω h F hF (fun r h1 h2 => hOF (hpath ω hω _ h1 h2)) _ ⟨h.le, le_rfl⟩
  have hdomP : ∀ ω, M ω < ⊤ → ω ∈ A → α ω < β ω → ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω →
      |V (Z s ω)| ≤ Gd ω := by
    intro ω hfin hω hlt s hs1 hs2
    have hmem : Z s ω ∈ F ∩ Metric.closedBall 0 (M ω).toReal := by
      refine hboth ω hω hlt _ (hF.inter Metric.isClosed_closedBall) (fun r h1 h2 => ?_) s
        ⟨hs1, hs2⟩
      refine ⟨hOF (hpath ω hω _ h1 h2), mem_closedBall_zero_iff.2 ?_⟩
      have hle : (‖Z (r : ℝ).toNNReal ω‖₊ : ℝ≥0∞) ≤ M ω := by
        rw [← hMq_eq r ω hω h1 h2]; exact le_iSup (fun r => Mq r ω) r
      have h3 := ENNReal.toReal_mono hfin.ne hle
      simpa using h3
    have hn : ‖Z s ω‖ ≤ (M ω).toReal := mem_closedBall_zero_iff.1 hmem.2
    refine le_trans (hVg _ hmem.1) ?_
    have hX : 0 ≤ 1 + ‖Z s ω‖ ^ p := by positivity
    calc c * (1 + ‖Z s ω‖ ^ p) ≤ |c| * (1 + ‖Z s ω‖ ^ p) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) hX
      _ ≤ Gd ω := mul_le_mul_of_nonneg_left
          (add_le_add (le_refl 1) (pow_le_pow_left₀ (norm_nonneg _) hn p)) (abs_nonneg c)
  have hdom : ∀ᵐ ω ∂P, ω ∈ A → α ω < β ω →
      ∀ s : ℝ≥0, α ω ≤ s → s ≤ β ω → |V (Z s ω)| ≤ Gd ω := by
    filter_upwards [hMfin] with ω hfin using hdomP ω hfin
  have hRfin : ∀ᵐ ω ∂P, R ω < ⊤ := ae_lt_top' hR1 hR2.ne
  have hZcont : ∀ ω ∈ A, ContinuousOn (fun s : ℝ => Z s.toNNReal ω)
      (Set.Ioo (α ω : ℝ) (β ω : ℝ)) := by
    intro ω hω
    refine (hcontI ω hω).comp continuous_real_toNNReal.continuousOn (fun s hs => ?_)
    have h := hIoo ω s hs
    exact ⟨h.1.le, h.2.le⟩
  have hfcont : ∀ ω ∈ A, ContinuousOn (fun s : ℝ => f (Z s.toNNReal ω))
      (Set.Ioo (α ω : ℝ) (β ω : ℝ)) :=
    fun ω hω => hf.comp (hZcont ω hω)
      (fun s hs => hpath ω hω _ (hIoo ω s hs).1 (hIoo ω s hs).2)
  have hii : ∀ᵐ ω ∂P, ω ∈ A →
      IntegrableOn (fun s : ℝ => f (Z s.toNNReal ω)) (Set.Ioo (α ω : ℝ) (β ω : ℝ)) := by
    filter_upwards [hRfin] with ω hfin hω
    refine ⟨(hfcont ω hω).aestronglyMeasurable measurableSet_Ioo, ?_⟩
    show ∫⁻ s in Set.Ioo (α ω : ℝ) (β ω : ℝ), ‖f (Z s.toNNReal ω)‖ₑ < ⊤
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact lt_of_le_of_lt (hRb ω hω) hfin
  have hfii : ∀ᵐ ω ∂P, ω ∈ A →
      IntervalIntegrable (fun s : ℝ => f (Z s.toNNReal ω)) volume (α ω : ℝ) (β ω : ℝ) := by
    filter_upwards [hii] with ω h hω
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast hαβ ω)).2 (h hω)

  have hIabs : Measurable (fun ω => A.indicator
      (fun ω => ∫ s in (α ω : ℝ)..(β ω : ℝ), |f (Z s.toNNReal ω)|) ω) := by
    have h := intMeas τ Z hcont hadapt' (fun ω => (α ω : ℝ)) (fun ω => (β ω : ℝ)) hαm hβm
      A hAm hτa (fun q => O.piecewise (fun y => |f y|) (fun _ => 0) q.2)
      ((hf.abs.measurable_piecewise continuousOn_const hO.measurableSet).comp measurable_snd)
    convert h using 1
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      rw [intervalIntegral.integral_of_le (by exact_mod_cast hαβ ω),
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
      simp only [Set.piecewise_eq_of_mem _ _ _ (hpath ω hω _ (hIoo ω s hs).1 (hIoo ω s hs).2)]
    · simp only [Set.indicator_of_notMem hω]
  have hIf : Measurable (fun ω => A.indicator
      (fun ω => ∫ s in (α ω : ℝ)..(β ω : ℝ), Real.exp (-ρ * s) * f (Z s.toNNReal ω)) ω) := by
    have h := intMeas τ Z hcont hadapt' (fun ω => (α ω : ℝ)) (fun ω => (β ω : ℝ)) hαm hβm
      A hAm hτa (fun q => Real.exp (-ρ * q.1) * O.piecewise f (fun _ => 0) q.2)
      ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
        ((hf.measurable_piecewise continuousOn_const hO.measurableSet).comp measurable_snd))
    convert h using 1
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      rw [intervalIntegral.integral_of_le (by exact_mod_cast hαβ ω),
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
      simp only [Set.piecewise_eq_of_mem _ _ _ (hpath ω hω _ (hIoo ω s hs).1 (hIoo ω s hs).2)]
    · simp only [Set.indicator_of_notMem hω]
  have hfint : Integrable (fun ω => A.indicator
      (fun ω => ∫ s in (α ω : ℝ)..(β ω : ℝ), |f (Z s.toNNReal ω)|) ω) P := by
    have hRi : Integrable (fun ω => (R ω).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hR1 hR2.ne
    refine hRi.mono' hIabs.aestronglyMeasurable ?_
    filter_upwards [hRfin] with ω hfin
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have hab : (α ω : ℝ) ≤ β ω := by exact_mod_cast hαβ ω
      have hnn : 0 ≤ ∫ s in (α ω : ℝ)..(β ω : ℝ), |f (Z s.toNNReal ω)| :=
        intervalIntegral.integral_nonneg hab (fun s _ => abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, intervalIntegral.integral_of_le hab,
        integral_Ioc_eq_integral_Ioo,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => abs_nonneg _)
          ((hfcont ω hω).abs.aestronglyMeasurable measurableSet_Ioo)]
      exact ENNReal.toReal_mono hfin.ne (hRb ω hω)
    · rw [Set.indicator_of_notMem hω, norm_zero]; exact ENNReal.toReal_nonneg

  have h0 := piece_ineq P 𝔽 W hW b σ hbσ τ ζ Z hZ O hO V f (hV.mono (closure_minimal hOF hF))
    hf ρ happrox α β hα hβ hαβ T hβT A hA hτα hpath Gd hGd hdom hfii hfint

  have hZαA : Measurable (A.indicator (fun ω => Z (α ω) ω)) :=
    (stoppedValue_stronglyMeasurable 𝔽 hrc τ Z hcont hadapt α hα A hA hτα).measurable.mono
      hα.measurableSpace_le le_rfl
  have hAβ : MeasurableSet[hβ.measurableSpace] A :=
    hα.measurableSpace_mono hβ (fun ω => WithTop.coe_le_coe.2 (hαβ ω)) _ hA
  have hZβA : Measurable (A.indicator (fun ω => Z (β ω) ω)) :=
    (stoppedValue_stronglyMeasurable 𝔽 hrc τ Z hcont hadapt β hβ A hAβ
      (fun ω hω => le_trans (hτα ω hω) (by exact_mod_cast hαβ ω))).measurable.mono
      hβ.measurableSpace_le le_rfl
  have hVt : Measurable (F.piecewise V (fun _ => 0)) :=
    hV.measurable_piecewise continuousOn_const hF.measurableSet
  have hmeas : Measurable (fun ω => A.indicator (dyn Z V f ρ α β) ω) := by
    have hm1 : Measurable (fun ω => A.indicator (fun ω => Real.exp (-ρ * α ω) *
        F.piecewise V (fun _ => 0) (A.indicator (fun ω => Z (α ω) ω) ω)) ω) :=
      ((Real.measurable_exp.comp (measurable_const.mul hαm)).mul (hVt.comp hZαA)).indicator hAm
    have hm2 : Measurable (fun ω => A.indicator (fun ω => Real.exp (-ρ * β ω) *
        F.piecewise V (fun _ => 0) (A.indicator (fun ω => Z (β ω) ω) ω)) ω) :=
      ((Real.measurable_exp.comp (measurable_const.mul hβm)).mul (hVt.comp hZβA)).indicator hAm
    convert (hm1.sub hm2).sub hIf using 1
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Pi.sub_apply, dyn]
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        Set.piecewise_eq_of_mem _ _ _ (hZα ω hω), Set.piecewise_eq_of_mem _ _ _ (hZβ ω hω)]
    · simp only [Set.indicator_of_notMem hω, Pi.sub_apply, sub_zero]
  have hbound : ∀ᵐ ω ∂P, ‖A.indicator (dyn Z V f ρ α β) ω‖ ≤ 2 * Gd ω + A.indicator
      (fun ω => ∫ s in (α ω : ℝ)..(β ω : ℝ), |f (Z s.toNNReal ω)|) ω := by
    filter_upwards [hMfin, hfii] with ω hfin hii'
    have hab : (α ω : ℝ) ≤ β ω := by exact_mod_cast hαβ ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.norm_eq_abs]
      have hnn : 0 ≤ ∫ s in (α ω : ℝ)..(β ω : ℝ), |f (Z s.toNNReal ω)| :=
        intervalIntegral.integral_nonneg hab (fun s _ => abs_nonneg _)
      rcases eq_or_lt_of_le (hαβ ω) with h | h
      · have h0' : dyn Z V f ρ α β ω = 0 := by
          simp only [dyn, h, intervalIntegral.integral_same, sub_self]
        rw [h0', abs_zero]
        linarith [hGd0 ω]
      · have hi := hii' hω
        have e1 : |Real.exp (-ρ * α ω) * V (Z (α ω) ω)| ≤ Gd ω := by
          rw [abs_mul, Real.abs_exp]
          have hle : Real.exp (-ρ * α ω) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [NNReal.coe_nonneg (α ω)])
          calc _ ≤ 1 * |V (Z (α ω) ω)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ ≤ Gd ω := by rw [one_mul]; exact hdomP ω hfin hω h _ le_rfl (hαβ ω)
        have e2 : |Real.exp (-ρ * β ω) * V (Z (β ω) ω)| ≤ Gd ω := by
          rw [abs_mul, Real.abs_exp]
          have hle : Real.exp (-ρ * β ω) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [NNReal.coe_nonneg (β ω)])
          calc _ ≤ 1 * |V (Z (β ω) ω)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ ≤ Gd ω := by rw [one_mul]; exact hdomP ω hfin hω h _ (hαβ ω) le_rfl
        have e3 : |∫ s in (α ω : ℝ)..(β ω : ℝ), Real.exp (-ρ * s) * f (Z s.toNNReal ω)| ≤
            ∫ s in (α ω : ℝ)..(β ω : ℝ), |f (Z s.toNNReal ω)| := by
          refine le_trans (intervalIntegral.abs_integral_le_integral_abs hab) ?_
          have hg : ContinuousOn (fun s : ℝ => Real.exp (-ρ * s)) (Set.uIcc (α ω : ℝ) (β ω)) :=
            (by fun_prop : Continuous fun s : ℝ => Real.exp (-ρ * s)).continuousOn
          refine intervalIntegral.integral_mono_on hab (hi.continuousOn_mul hg).abs hi.abs
            (fun s hs => ?_)
          rw [abs_mul, Real.abs_exp]
          have hs0 : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1
          have hle : Real.exp (-ρ * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          calc _ ≤ 1 * |f (Z s.toNNReal ω)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ = _ := one_mul _
        obtain ⟨a1, a2⟩ := abs_le.1 e1
        obtain ⟨b1, b2⟩ := abs_le.1 e2
        obtain ⟨c1, c2⟩ := abs_le.1 e3
        unfold dyn
        rw [abs_le]
        constructor <;> linarith
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, norm_zero]
      linarith [hGd0 ω]
  exact ⟨Integrable.mono' ((hGd.const_mul 2).add hfint) hmeas.aestronglyMeasurable hbound, h0⟩

end Abstract

section Game

lemma stop_setup (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (x : State d) (hx : x ∈ G.S) (π : Profile G) (hπ : ∀ i, IsStrategy G i (π.C i) (π.ξ i))
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsRealization P 𝔽 W G x π Y) (n : ℕ) (T : ℝ≥0) :
    ∃ hα : IsStoppingTime 𝔽 (fun ω => ((al G x π (pathOf Y ω) n T : ℝ≥0) : WithTop ℝ≥0)),
      IsStoppingTime 𝔽 (fun ω => ((be G x π (pathOf Y ω) n T : ℝ≥0) : WithTop ℝ≥0)) ∧
      MeasurableSet[hα.measurableSpace] {ω | pA G x π (pathOf Y ω) n T} := by
  obtain ⟨hst1, hst2⟩ := stage_stopping P 𝔽 W hW G hG x hx π hπ Y hY n
  have hα : IsStoppingTime 𝔽 (fun ω => ((al G x π (pathOf Y ω) n T : ℝ≥0) : WithTop ℝ≥0)) := by
    have hfun : (fun ω => ((al G x π (pathOf Y ω) n T : ℝ≥0) : WithTop ℝ≥0)) =
        fun ω => min (aliveTime G x π (pathOf Y ω) n : WithTop ℝ≥0) ((T : ℝ≥0) : WithTop ℝ≥0) :=
      funext fun ω => coe_al
    rw [hfun]; exact hst1.min_const T
  have hβ : IsStoppingTime 𝔽 (fun ω => ((be G x π (pathOf Y ω) n T : ℝ≥0) : WithTop ℝ≥0)) := by
    have hfun : (fun ω => ((be G x π (pathOf Y ω) n T : ℝ≥0) : WithTop ℝ≥0)) =
        fun ω => min (pieceEnd G x π (pathOf Y ω) n : WithTop ℝ≥0) ((T : ℝ≥0) : WithTop ℝ≥0) :=
      funext fun ω => coe_be
    rw [hfun]; exact hst2.min_const T
  refine ⟨hα, hβ, ?_⟩
  have h := hα.measurableSet_lt' T
  convert h using 1
  ext ω
  simp only [Set.mem_setOf_eq]
  change pA G x π (pathOf Y ω) n T ↔
    ((al G x π (pathOf Y ω) n T : ℝ≥0) : ℝ≥0∞) < ((T : ℝ≥0) : ℝ≥0∞)
  rw [coe_al, pA_iff, min_lt_iff]
  simp

theorem game_core (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (x : State d) (hx : x ∈ G.S) (π : Profile G) (hπ : ∀ i, IsStrategy G i (π.C i) (π.ξ i))
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsRealization P 𝔽 W G x π Y) (i : Player)
    (hrun : InL1 P (fun ω => runningAbs G x π (pathOf Y ω) i))
    (hsup : ∀ q : ℕ, ∫⁻ ω, supNorm G x π (pathOf Y ω) ^ q ∂P < ⊤)
    (O : Set (State d)) (hO : IsOpen O) (hCO : π.C .one ∩ π.C .two ⊆ O) (hOS : O ⊆ G.S)
    (Vf f : State d → ℝ) (hVc : ContinuousOn Vf (closure G.S))
    (hVg : HasPolyGrowth Vf (closure G.S))
    (hfc : ContinuousOn f G.S) (hfa : ∀ y, |f y| = |G.f i y|)
    (happrox : ∀ K : Set (State d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∃ u : State d → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
        ∀ y ∈ K, |u y - Vf y| ≤ ε ∧ generator G.b G.σ u y - G.ρ i * u y + f y ≤ ε)
    (n : ℕ) (T : ℝ≥0) :
    Integrable (fun ω => pieceVal G x π (pathOf Y ω) Vf f (G.ρ i) n T) P ∧
      0 ≤ ∫ ω, pieceVal G x π (pathOf Y ω) Vf f (G.ρ i) n T ∂P := by
  obtain ⟨c, p, hcp⟩ := hVg
  obtain ⟨hrun1, hrun2⟩ := hrun
  obtain ⟨hα, hβ, hA⟩ := stop_setup P 𝔽 W hW G hG x hx π hπ Y hY n T
  have hρ : 0 < G.ρ i := hG.2.2.2.2.2.1 i
  have hpost : ∀ ω, ∀ j, alive G x π (pathOf Y ω) j → (stage G x π (pathOf Y ω) j).time < ⊤ →
      pathOf Y ω j (stage G x π (pathOf Y ω) j).time.toNNReal =
        (stage G x π (pathOf Y ω) j).post :=
    fun ω j ha hf => real_post G x π P 𝔽 W hY ω j ha hf
  have hpv : (fun ω => pieceVal G x π (pathOf Y ω) Vf f (G.ρ i) n T) =
      fun ω => {ω | pA G x π (pathOf Y ω) n T}.indicator
        (dyn (Y n) Vf f (G.ρ i) (fun ω => al G x π (pathOf Y ω) n T)
          (fun ω => be G x π (pathOf Y ω) n T)) ω := by
    funext ω
    unfold pieceVal
    by_cases h : pA G x π (pathOf Y ω) n T
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h)]
      unfold dyn
      rw [aT_of_pA h, bT_of_pA h]
      try rfl
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h)]
  rw [hpv]
  refine abstract_piece P 𝔽 W hW G.b G.σ hG.1 _ _ (Y n) (hY.1 n) O hO (closure G.S)
    isClosed_closure (hOS.trans subset_closure) Vf f hVc c p hcp (hfc.mono hOS) (G.ρ i) hρ.le
    happrox (fun ω => al G x π (pathOf Y ω) n T) (fun ω => be G x π (pathOf Y ω) n T) hα hβ
    (fun ω => al_le_be) T (fun ω => be_le_T) _ hA ?_ ?_ ?_
    (fun ω => supNorm G x π (pathOf Y ω)) hsup ?_
    (fun ω => ENNReal.ofReal (Real.exp (G.ρ i * T)) * runningAbs G x π (pathOf Y ω) i) ?_ ?_
  · 
    intro ω hω
    have h : pA G x π (pathOf Y ω) n T := hω
    simp only [if_pos h.1]
    exact (coe_al_of_pA h).ge
  · 
    intro ω hω s h1 h2
    have h : pA G x π (pathOf Y ω) n T := hω
    have hm := path_mem h h1 h2
    exact hCO ⟨hm.1, hm.2.1⟩
  · 
    intro ω hω
    have h : pA G x π (pathOf Y ω) n T := hω
    have hfin : (stage G x π (pathOf Y ω) n).time < ⊤ := by
      rw [← coe_al_of_pA h]; exact ENNReal.coe_lt_top
    have heq : al G x π (pathOf Y ω) n T = (stage G x π (pathOf Y ω) n).time.toNNReal := by
      rw [← coe_al_of_pA h, ENNReal.toNNReal_coe]
    apply subset_closure
    show pathOf Y ω n (al G x π (pathOf Y ω) n T) ∈ G.S
    rw [heq, hpost ω n h.1 hfin]
    exact (post_pre_mem G x π (pathOf Y ω) (hpost ω) hG hx (fun j => (hπ j).2.2.1) n h.1).1
  · 
    intro ω hω s h1 h2
    have h : pA G x π (pathOf Y ω) n T := hω
    have hc := ctrl_eq_of h h1 h2
    unfold supNorm
    calc (‖Y n s ω‖₊ : ℝ≥0∞) = ‖ctrl G x π (pathOf Y ω) s‖₊ := by rw [hc.1]; rfl
      _ ≤ _ := le_iSup₂ (f := fun (s : ℝ≥0) (_ : (s : ℝ≥0∞) ≤ exitTime G x π (pathOf Y ω)) =>
            (‖ctrl G x π (pathOf Y ω) s‖₊ : ℝ≥0∞)) s hc.2
  · 
    unfold InL1
    refine ⟨hrun1.const_mul _, ?_⟩
    rw [lintegral_const_mul'' _ hrun1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrun2
  · 
    intro ω hω
    have h : pA G x π (pathOf Y ω) n T := hω
    unfold runningAbs
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_) (lintegral_mono_set ?_)
    · have hs0 : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1.le
      have h1 : al G x π (pathOf Y ω) n T < s.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hs.1
      have h2 : s.toNNReal < be G x π (pathOf Y ω) n T :=
        (Real.toNNReal_lt_iff_lt_coe hs0).2 hs.2
      have hc := ctrl_eq_of h h1 h2
      have hsT : s ≤ T := le_trans hs.2.le (by exact_mod_cast be_le_T)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hc.1, hfa]
      apply ENNReal.ofReal_le_ofReal
      have he : 1 ≤ Real.exp (G.ρ i * T) * Real.exp (-G.ρ i * s) := by
        rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
      have ha := abs_nonneg (G.f i (Y n s.toNNReal ω))
      show |G.f i (Y n s.toNNReal ω)| ≤
        Real.exp (G.ρ i * T) * (Real.exp (-G.ρ i * s) * |G.f i (Y n s.toNNReal ω)|)
      nlinarith
    · intro s hs
      have hs0 : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1.le
      have h2 : s.toNNReal < be G x π (pathOf Y ω) n T :=
        (Real.toNNReal_lt_iff_lt_coe hs0).2 hs.2
      refine ⟨hs0, ?_⟩
      show ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < exitTime G x π (pathOf Y ω)
      exact lt_of_lt_of_le (by exact_mod_cast h2) (be_le_exitTime h)

theorem endpoints_ind (hW : IsBrownianBasis P 𝔽 W) (G : Game d k)
    (hG : G.Standing) (x : State d) (hx : x ∈ G.S) (π : Profile G)
    (hπ : ∀ i, IsStrategy G i (π.C i) (π.ξ i))
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsRealization P 𝔽 W G x π Y) (n : ℕ) (T : ℝ≥0) :
    MeasurableSet {ω | pA G x π (pathOf Y ω) n T} ∧
    Measurable (fun ω => {ω | pA G x π (pathOf Y ω) n T}.indicator
      (fun ω => (aT G x π (pathOf Y ω) n T : ℝ)) ω) ∧
    Measurable (fun ω => {ω | pA G x π (pathOf Y ω) n T}.indicator
      (fun ω => (bT G x π (pathOf Y ω) n T : ℝ)) ω) ∧
    Measurable (fun ω => {ω | pA G x π (pathOf Y ω) n T}.indicator
      (fun ω => Y n (aT G x π (pathOf Y ω) n T) ω) ω) ∧
    Measurable (fun ω => {ω | pA G x π (pathOf Y ω) n T}.indicator
      (fun ω => Y n (bT G x π (pathOf Y ω) n T) ω) ω) := by
  obtain ⟨hα, hβ, hA⟩ := stop_setup P 𝔽 W hW G hG x hx π hπ Y hY n T
  have hrc : ∀ t : ℝ≥0, 𝔽 t = ⨅ s ∈ Set.Ioi t, 𝔽 s := hW.2.1.1
  have hAm : MeasurableSet {ω | pA G x π (pathOf Y ω) n T} := hα.measurableSpace_le _ hA
  have hAβ : MeasurableSet[hβ.measurableSpace] {ω | pA G x π (pathOf Y ω) n T} :=
    hα.measurableSpace_mono hβ (fun ω => WithTop.coe_le_coe.2 al_le_be) _ hA
  obtain ⟨hcont, hadapt, -, -⟩ := hY.1 n
  have hZα := stoppedValue_stronglyMeasurable 𝔽 hrc _ (Y n) hcont hadapt _ hα _ hA
    (fun ω hω => by
      have h : pA G x π (pathOf Y ω) n T := hω
      simp only [if_pos h.1]; exact (coe_al_of_pA h).ge)
  have hZβ := stoppedValue_stronglyMeasurable 𝔽 hrc _ (Y n) hcont hadapt _ hβ _ hAβ
    (fun ω hω => by
      have h : pA G x π (pathOf Y ω) n T := hω
      simp only [if_pos h.1]
      exact le_trans (coe_al_of_pA h).ge (by exact_mod_cast al_le_be))
  have hα0 := meas_nnreal_of_ist hα
  have hβ0 := meas_nnreal_of_ist hβ
  refine ⟨hAm, ?_, ?_, ?_, ?_⟩
  · convert (measurable_coe_nnreal_real.comp hα0).indicator hAm using 1
    funext ω
    by_cases h : pA G x π (pathOf Y ω) n T
    · rw [Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h),
        Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h), aT_of_pA h]
      rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h),
        Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h)]
  · convert (measurable_coe_nnreal_real.comp hβ0).indicator hAm using 1
    funext ω
    by_cases h : pA G x π (pathOf Y ω) n T
    · rw [Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h),
        Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h), bT_of_pA h]
      rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h),
        Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h)]
  · convert hZα.measurable.mono hα.measurableSpace_le le_rfl using 1
    funext ω
    by_cases h : pA G x π (pathOf Y ω) n T
    · rw [Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h),
        Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h), aT_of_pA h]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h),
        Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h)]
  · convert hZβ.measurable.mono hβ.measurableSpace_le le_rfl using 1
    funext ω
    by_cases h : pA G x π (pathOf Y ω) n T
    · rw [Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h),
        Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h), bT_of_pA h]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h),
        Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h)]

end Game

end GameP

theorem piece_game_le (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (x : State d) (hx : x ∈ G.S) (i : Player)
    (π : Profile G) (hC : π.C i.other = contRegion G V δ i.other)
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsAdmissible P 𝔽 W G x π Y) (n : ℕ) (T : ℝ≥0) :
    Integrable (fun ω => pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T) P ∧
      0 ≤ ∫ ω, pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T ∂P := by
  obtain ⟨hπ, hYR, hL1, hsupf, -⟩ := hY
  refine GameP.game_core P 𝔽 W hW G hG x hx π hπ Y hYR i (hL1 i).1 hsupf
    (contRegion G V δ i.other) (contRegion_isOpen G hG V δ hV i.other) ?_ (fun y hy => hy.1)
    (V i) (G.f i) (hV i).2.2.2.1.2.2.1 (hV i).2.2.2.1.2.2.2 (hG.2.2.2.2.2.2.1 i)
    (fun _ => rfl) (fun K hK hKO ε hε => supersolution_approx G hG V δ hV i K hK hKO ε hε) n T
  intro y hy
  rw [← hC]
  cases i
  · exact hy.2
  · exact hy.1

theorem piece_game_eq (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (x : State d) (hx : x ∈ G.S) (i : Player)
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsAdmissible P 𝔽 W G x (starProfile G V δ) Y)
    (n : ℕ) (T : ℝ≥0) :
    Integrable (fun ω => pieceVal G x (starProfile G V δ) (pathOf Y ω) (V i) (G.f i) (G.ρ i)
        n T) P ∧
      ∫ ω, pieceVal G x (starProfile G V δ) (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T ∂P = 0 := by
  obtain ⟨hπ, hYR, hL1, hsupf, -⟩ := hY
  have hO : IsOpen (contRegion G V δ .one ∩ contRegion G V δ .two) :=
    (contRegion_isOpen G hG V δ hV .one).inter (contRegion_isOpen G hG V δ hV .two)
  have h1 := GameP.game_core P 𝔽 W hW G hG x hx (starProfile G V δ) hπ Y hYR i (hL1 i).1 hsupf
    (contRegion G V δ .one ∩ contRegion G V δ .two) hO subset_rfl (fun y hy => hy.1.1)
    (V i) (G.f i) (hV i).2.2.2.1.2.2.1 (hV i).2.2.2.1.2.2.2 (hG.2.2.2.2.2.2.1 i) (fun _ => rfl)
    (fun K hK hKO ε hε => by
      obtain ⟨u, hu1, hu2, hu3⟩ := exact_local_approx G hG V δ hV i K hK hKO
      refine ⟨u, hu1, hu2, fun y hy => ⟨?_, ?_⟩⟩
      · rw [(hu3 y hy).1, sub_self, abs_zero]; exact hε.le
      · rw [(hu3 y hy).2]; exact hε.le) n T
  have hVg' : HasPolyGrowth (fun y => -V i y) (closure G.S) := by
    obtain ⟨c, p, h⟩ := (hV i).2.2.2.1.2.2.2
    exact ⟨c, p, fun y hy => by rw [abs_neg]; exact h y hy⟩
  have h2 := GameP.game_core P 𝔽 W hW G hG x hx (starProfile G V δ) hπ Y hYR i (hL1 i).1 hsupf
    (contRegion G V δ .one ∩ contRegion G V δ .two) hO subset_rfl (fun y hy => hy.1.1)
    (fun y => -V i y) (fun y => -G.f i y) (hV i).2.2.2.1.2.2.1.neg hVg'
    (hG.2.2.2.2.2.2.1 i).neg (fun y => abs_neg _)
    (fun K hK hKO ε hε => by
      obtain ⟨u, hu1, hu2, hu3⟩ := exact_local_approx G hG V δ hV i K hK hKO
      refine ⟨fun y => -u y, hu1.neg, hu2.neg, fun y hy => ⟨?_, ?_⟩⟩
      · show |-u y - -V i y| ≤ ε
        rw [(hu3 y hy).1, sub_self, abs_zero]; exact hε.le
      · rw [GameP.generator_neg]; linarith [(hu3 y hy).2]) n T
  have hneg : ∀ ω, pieceVal G x (starProfile G V δ) (pathOf Y ω) (fun y => -V i y)
      (fun y => -G.f i y) (G.ρ i) n T =
      -pieceVal G x (starProfile G V δ) (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T := by
    intro ω
    unfold pieceVal
    split_ifs
    · simp only [mul_neg, intervalIntegral.integral_neg]; ring
    · simp
  refine ⟨h1.1, ?_⟩
  have h3 : ∫ ω, pieceVal G x (starProfile G V δ) (pathOf Y ω) (fun y => -V i y)
      (fun y => -G.f i y) (G.ρ i) n T ∂P =
      -∫ ω, pieceVal G x (starProfile G V δ) (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T ∂P := by
    simp_rw [hneg]; exact integral_neg _
  linarith [h1.2, h2.2, h3]

end IG
end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open ImpulseGames.Verification

namespace IG

namespace Book

open Classical

variable {d k : ℕ}

lemma telescope (p : ℕ → Prop) [DecidablePred p] (hp0 : p 0) (hanti : ∀ n, p (n + 1) → p n)
    (u w c q I : ℕ → ℝ) (hlink : ∀ n, p (n + 1) → w n = c (n + 1)) (N : ℕ) :
    u 0 = (∑ n ∈ Finset.range (N + 1), if p n then u n - w n - I n else 0)
      + (∑ n ∈ Finset.range (N + 1), if p n ∧ 1 ≤ n then c n - u n - q n else 0)
      + (∑ n ∈ Finset.range (N + 1), if p n then I n else 0)
      + (∑ n ∈ Finset.range (N + 1), if p n ∧ 1 ≤ n then q n else 0)
      + w (Nat.findGreatest p N) := by
  induction N with
  | zero => simp [hp0]
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
      Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1), Nat.findGreatest_succ]
    by_cases h : p (N + 1)
    · have hN : Nat.findGreatest p N = N := Nat.findGreatest_eq (hanti N h)
      have h1 : p (N + 1) ∧ 1 ≤ N + 1 := ⟨h, by omega⟩
      simp only [if_pos h, if_pos h1]
      rw [hN, hlink N h] at ih
      linarith
    · have h1 : ¬ (p (N + 1) ∧ 1 ≤ N + 1) := fun h' => h h'.1
      simp only [if_neg h, if_neg h1]
      linarith

lemma chain (p D : ℕ → Prop) (hanti : ∀ n, p (n + 1) → p n) (u w c q : ℕ → ℝ) (B : ℝ)
    (K : ℕ) (hK : ¬ p K) (hlink : ∀ n, p (n + 1) → w n = c (n + 1))
    (hΨ : ∀ n, p n → 1 ≤ n → u n + q n ≤ c n)
    (hdeg : ∀ n, p n → D n → w n = u n ∧ p (n + 1))
    (hgood : ∀ n, p n → ¬ D n → -B ≤ w n ∧ -B ≤ u n) :
    ∀ n, p n → -B - ∑ m ∈ Finset.range K, |q m| ≤ w n := by
  have hmono : ∀ n m, n ≤ m → p m → p n := by
    intro n m hnm hm
    induction m, hnm using Nat.le_induction with
    | base => exact hm
    | succ m _ ih => exact ih (hanti m hm)
  have hlt : ∀ n, p n → n < K := by
    intro n hn
    by_contra h
    exact hK (hmono K n (by omega) hn)
  have key : ∀ j n, K - n = j → p n →
      -B - ∑ m ∈ Finset.Ico (n + 1) K, |q m| ≤ w n := by
    intro j
    induction j with
    | zero =>
      intro n hj hn
      have := hlt n hn
      omega
    | succ j ih =>
      intro n hj hn
      have hsum0 : 0 ≤ ∑ m ∈ Finset.Ico (n + 1) K, |q m| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      by_cases hD : D n
      · obtain ⟨hwu, hp1⟩ := hdeg n hn hD
        have hn1 : n + 1 < K := hlt (n + 1) hp1
        rw [Finset.sum_eq_sum_Ico_succ_bot hn1]
        have hsum1 : 0 ≤ ∑ m ∈ Finset.Ico (n + 1 + 1) K, |q m| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hc := hΨ (n + 1) hp1 (by omega)
        have hw := hlink n hp1
        have hq := neg_abs_le (q (n + 1))
        by_cases hD1 : D (n + 1)
        · have h2 := (hdeg (n + 1) hp1 hD1).1
          have h3 := ih (n + 1) (by omega) hp1
          linarith
        · have h2 := (hgood (n + 1) hp1 hD1).2
          linarith
      · have := (hgood n hn hD).1
        linarith
  intro n hn
  have h1 := key (K - n) n rfl hn
  have hsub : ∑ m ∈ Finset.Ico (n + 1) K, |q m| ≤ ∑ m ∈ Finset.range K, |q m| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      simp only [Finset.mem_range]; omega
    · intro _ _ _; exact abs_nonneg _
  linarith

lemma other_other (i : Player) : i.other.other = i := by cases i <;> rfl

lemma eq_other_of_ne {i j : Player} (h : j ≠ i) : j = i.other := by
  cases i <;> cases j <;> simp_all [Player.other]

section Path

variable (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
  (V : Player → State d → ℝ) (i : Player) (T : ℝ≥0)

noncomputable def uu (n : ℕ) : ℝ :=
  Real.exp (-G.ρ i * aT G x π y n T) * V i (y n (aT G x π y n T))

noncomputable def ww (n : ℕ) : ℝ :=
  Real.exp (-G.ρ i * bT G x π y n T) * V i (y n (bT G x π y n T))

noncomputable def II (n : ℕ) : ℝ :=
  ∫ s in (aT G x π y n T : ℝ)..(bT G x π y n T : ℝ),
    Real.exp (-G.ρ i * s) * G.f i (y n s.toNNReal)

noncomputable def cc (n : ℕ) : ℝ :=
  Real.exp (-G.ρ i * aT G x π y n T) * V i (stage G x π y n).pre

noncomputable def jumpPay (n : ℕ) : ℝ :=
  if (stage G x π y n).mover = i then
    G.cost i (stage G x π y n).pre (π.ξ i (stage G x π y n).pre)
  else G.gain i (stage G x π y n).pre (π.ξ i.other (stage G x π y n).pre)

noncomputable def qq (n : ℕ) : ℝ :=
  if pA G x π y n T ∧ 1 ≤ n then
    Real.exp (-G.ρ i * aT G x π y n T) * jumpPay G x π y i n else 0

noncomputable def Rem (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (N + 1), if pA G x π y n T then II G x π y i T n else 0)
    + (∑ n ∈ Finset.range (N + 1), qq G x π y i T n)
    + ww G x π y V i T (Nat.findGreatest (fun n => pA G x π y n T) N)

lemma aT_of_pA {n : ℕ} (h : pA G x π y n T) :
    aT G x π y n T = (stage G x π y n).time.toNNReal := by
  unfold aT; rw [min_eq_left h.2.le]

lemma aT_coe_of_pA {n : ℕ} (h : pA G x π y n T) :
    ((aT G x π y n T : ℝ≥0) : ℝ≥0∞) = (stage G x π y n).time := by
  rw [aT_of_pA G x π y T h, ENNReal.coe_toNNReal (lt_of_lt_of_le h.2 le_top).ne]

lemma bT_coe (n : ℕ) : ((bT G x π y n T : ℝ≥0) : ℝ≥0∞) =
    min (min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS) (T : ℝ≥0∞) := by
  unfold bT
  exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

lemma bT_le_T (n : ℕ) : bT G x π y n T ≤ T := by
  have := bT_coe G x π y T n
  have h2 : ((bT G x π y n T : ℝ≥0) : ℝ≥0∞) ≤ T := by rw [this]; exact min_le_right _ _
  exact_mod_cast h2

lemma pA_zero (hT : 0 < T) : pA G x π y 0 T :=
  ⟨alive_zero G x π y, by rw [time_zero]; exact_mod_cast hT⟩

lemma pA_anti (n : ℕ) (h : pA G x π y (n + 1) T) : pA G x π y n T :=
  ⟨alive_mono G x π y (Nat.le_succ n) h.1, lt_of_le_of_lt (time_le_succ G x π y n) h.2⟩

lemma pA_mono {n m : ℕ} (hnm : n ≤ m) (h : pA G x π y m T) : pA G x π y n T :=
  ⟨alive_mono G x π y hnm h.1, lt_of_le_of_lt (time_mono G x π y hnm) h.2⟩

lemma bT_of_pA_succ {n : ℕ} (h : pA G x π y (n + 1) T) :
    bT G x π y n T = aT G x π y (n + 1) T := by
  have h1 : (stage G x π y (n + 1)).time < (stage G x π y (n + 1)).exitS := h.1 (n + 1) le_rfl
  unfold bT aT
  rw [min_eq_left h1.le]

lemma aT_le_bT {n : ℕ} (h : pA G x π y n T) : aT G x π y n T ≤ bT G x π y n T := by
  have h1 : ((aT G x π y n T : ℝ≥0) : ℝ≥0∞) ≤ (bT G x π y n T : ℝ≥0∞) := by
    rw [aT_coe_of_pA G x π y T h, bT_coe]
    refine le_min (le_min (time_le_succ G x π y n) ?_) h.2.le
    rw [exitS_succ]; exact le_exitAfter _ _ _
  exact_mod_cast h1

lemma pre_eq (n : ℕ) (hf : (stage G x π y (n + 1)).time < ⊤) :
    (stage G x π y (n + 1)).pre = y n (stage G x π y (n + 1)).time.toNNReal := by
  rw [pre_succ]
  apply path_eq_y
  rw [ENNReal.coe_toNNReal hf.ne]; exact time_le_succ G x π y n

lemma ww_link (n : ℕ) (h : pA G x π y (n + 1) T) :
    ww G x π y V i T n = cc G x π y V i T (n + 1) := by
  unfold ww cc
  rw [bT_of_pA_succ G x π y T h, aT_of_pA G x π y T h,
    pre_eq G x π y n (lt_of_lt_of_le h.2 le_top)]

lemma uu_post (hpost : ∀ n, alive G x π y n → (stage G x π y n).time < ⊤ →
      y n (stage G x π y n).time.toNNReal = (stage G x π y n).post)
    {n : ℕ} (h : pA G x π y n T) :
    uu G x π y V i T n =
      Real.exp (-G.ρ i * aT G x π y n T) * V i (stage G x π y n).post := by
  unfold uu
  rw [aT_of_pA G x π y T h, hpost n h.1 (lt_of_lt_of_le h.2 le_top)]

lemma uu_zero (hpost : ∀ n, alive G x π y n → (stage G x π y n).time < ⊤ →
      y n (stage G x π y n).time.toNNReal = (stage G x π y n).post) (hT : 0 < T) :
    uu G x π y V i T 0 = V i x := by
  rw [uu_post G x π y V i T hpost (pA_zero G x π y T hT), aT_of_pA G x π y T (pA_zero G x π y T hT)]
  simp [stage]

lemma pre_not_mem (hcont : ∀ n, alive G x π y n →
      ContinuousOn (y n) {s | (stage G x π y n).time ≤ (s : ℝ≥0∞)})
    (hCo : ∀ j, IsOpen (π.C j)) (n : ℕ) (ha : alive G x π y (n + 1)) :
    (stage G x π y (n + 1)).pre ∉ π.C (stage G x π y (n + 1)).mover := by
  have hmov : (stage G x π y (n + 1)).mover = (stage G x π y (n + 1)).mover := rfl
  have hfin : (stage G x π y (n + 1)).time < ⊤ := lt_of_lt_of_le (ha (n + 1) le_rfl) le_top
  rw [pre_succ, time_succ_of_mover G x π y n _ hmov]
  apply not_mem_exitAfter (hCo _)
  · have han : alive G x π y n := alive_mono G x π y (Nat.le_succ n) ha
    exact (hcont n han).congr (fun s hs => path_eq_y G x π y n s hs)
  · rw [← time_succ_of_mover G x π y n _ hmov]; exact hfin

end Path

section Jump

variable {G : Game d k} {V : Player → State d → ℝ} {δ : (i : Player) → State d → G.Imp i}

lemma own_le (hV : VerificationHypotheses G V δ) (i : Player) {z : State d} (hz : z ∈ G.S)
    (w : G.Imp i) (hw : w ∈ G.Z i) : V i (G.Γ i z w) + G.cost i z w ≤ V i z := by
  have hmax := ((hV i).1.2 z hz).2
  have h1 : V i (G.Γ i z w) + G.cost i z w ≤ interventionOp G V δ i z := by
    unfold interventionOp
    by_cases hwd : w = δ i z
    · rw [hwd]
    · exact (hmax w hw hwd).le
  have h2 := (hV i.other).2.2.1.2.1 z hz
  rw [other_other] at h2
  linarith

lemma own_eq (hV : VerificationHypotheses G V δ) (i : Player) {z : State d} (hz : z ∈ G.S)
    (hnot : z ∉ contRegion G V δ i) : V i (G.Γ i z (δ i z)) + G.cost i z (δ i z) = V i z := by
  have h2 := (hV i.other).2.2.1.2.1 z hz
  rw [other_other] at h2
  have h3 : ¬ (interventionOp G V δ i z - V i z < 0) := fun h => hnot ⟨hz, h⟩
  unfold interventionOp at h2 h3
  linarith

lemma opp_eq (hV : VerificationHypotheses G V δ) (i : Player) {z : State d} (hz : z ∈ G.S)
    (hnot : z ∉ contRegion G V δ i.other) :
    V i (G.Γ i.other z (δ i.other z)) + G.gain i z (δ i.other z) = V i z := by
  have h2 := (hV i).2.2.1.2.1 z hz
  have h3 : ¬ (interventionOp G V δ i.other z - V i.other z < 0) := fun h => hnot ⟨hz, h⟩
  have h4 := (hV i).2.2.1.2.2.1 z hz (by linarith)
  unfold opponentOp at h4
  linarith

variable (x : State d) {π : Profile G} (y : ℕ → ℝ≥0 → State d) (i : Player)

lemma jump_le (hV : VerificationHypotheses G V δ) (hC : π.C i.other = contRegion G V δ i.other)
    (hξ : π.ξ i.other = δ i.other) (hZ : ∀ z ∈ G.S, π.ξ i z ∈ G.Z i) (n : ℕ)
    (hfin : (stage G x π y (n + 1)).time < ⊤) (hpre : (stage G x π y (n + 1)).pre ∈ G.S)
    (hnot : (stage G x π y (n + 1)).pre ∉ π.C (stage G x π y (n + 1)).mover) :
    V i (stage G x π y (n + 1)).post + jumpPay G x π y i (n + 1) ≤
      V i (stage G x π y (n + 1)).pre := by
  unfold jumpPay
  rw [post_succ, if_pos hfin]
  generalize (stage G x π y (n + 1)).pre = z at hpre hnot ⊢
  generalize (stage G x π y (n + 1)).mover = mv at hnot ⊢
  by_cases hm : mv = i
  · subst hm
    rw [if_pos rfl]
    exact own_le hV mv hpre _ (hZ z hpre)
  · rw [if_neg hm]
    have hm' := eq_other_of_ne hm
    subst hm'
    rw [hξ]
    rw [hC] at hnot
    exact (opp_eq hV i hpre hnot).le

lemma jump_eq (hV : VerificationHypotheses G V δ) (hC : π.C i.other = contRegion G V δ i.other)
    (hξ : π.ξ i.other = δ i.other) (hCi : π.C i = contRegion G V δ i) (hξi : π.ξ i = δ i)
    (n : ℕ) (hfin : (stage G x π y (n + 1)).time < ⊤) (hpre : (stage G x π y (n + 1)).pre ∈ G.S)
    (hnot : (stage G x π y (n + 1)).pre ∉ π.C (stage G x π y (n + 1)).mover) :
    V i (stage G x π y (n + 1)).post + jumpPay G x π y i (n + 1) =
      V i (stage G x π y (n + 1)).pre := by
  unfold jumpPay
  rw [post_succ, if_pos hfin]
  generalize (stage G x π y (n + 1)).pre = z at hpre hnot ⊢
  generalize (stage G x π y (n + 1)).mover = mv at hnot ⊢
  by_cases hm : mv = i
  · subst hm
    rw [if_pos rfl, hξi]
    rw [hCi] at hnot
    exact own_eq hV mv hpre hnot
  · rw [if_neg hm]
    have hm' := eq_other_of_ne hm
    subst hm'
    rw [hξ]
    rw [hC] at hnot
    exact opp_eq hV i hpre hnot

end Jump

section Psi

variable {G : Game d k} {V : Player → State d → ℝ} {δ : (i : Player) → State d → G.Imp i}
  (x : State d) {π : Profile G} (y : ℕ → ℝ≥0 → State d) (i : Player) (T : ℝ≥0)

lemma psi_le (hV : VerificationHypotheses G V δ) (hC : π.C i.other = contRegion G V δ i.other)
    (hξ : π.ξ i.other = δ i.other) (hZ : ∀ z ∈ G.S, π.ξ i z ∈ G.Z i)
    (hcont : ∀ n, alive G x π y n →
      ContinuousOn (y n) {s | (stage G x π y n).time ≤ (s : ℝ≥0∞)})
    (hpost : ∀ n, alive G x π y n → (stage G x π y n).time < ⊤ →
      y n (stage G x π y n).time.toNNReal = (stage G x π y n).post)
    (hmem : ∀ n, alive G x π y n → (1 ≤ n → (stage G x π y n).pre ∈ G.S))
    (hCo : ∀ j, IsOpen (π.C j)) {n : ℕ} (h : pA G x π y n T) (hn : 1 ≤ n) :
    uu G x π y V i T n + qq G x π y i T n ≤ cc G x π y V i T n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [uu_post G x π y V i T hpost h]
  unfold qq cc
  rw [if_pos ⟨h, hn⟩, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact jump_le x y i hV hC hξ hZ n' (lt_of_lt_of_le h.2 le_top) (hmem _ h.1 hn)
    (pre_not_mem G x π y hcont hCo n' h.1)

lemma psi_eq (hV : VerificationHypotheses G V δ) (hC : π.C i.other = contRegion G V δ i.other)
    (hξ : π.ξ i.other = δ i.other) (hCi : π.C i = contRegion G V δ i) (hξi : π.ξ i = δ i)
    (hcont : ∀ n, alive G x π y n →
      ContinuousOn (y n) {s | (stage G x π y n).time ≤ (s : ℝ≥0∞)})
    (hpost : ∀ n, alive G x π y n → (stage G x π y n).time < ⊤ →
      y n (stage G x π y n).time.toNNReal = (stage G x π y n).post)
    (hmem : ∀ n, alive G x π y n → (1 ≤ n → (stage G x π y n).pre ∈ G.S))
    (hCo : ∀ j, IsOpen (π.C j)) {n : ℕ} (h : pA G x π y n T) (hn : 1 ≤ n) :
    uu G x π y V i T n + qq G x π y i T n = cc G x π y V i T n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [uu_post G x π y V i T hpost h]
  unfold qq cc
  rw [if_pos ⟨h, hn⟩, ← mul_add]
  congr 1
  exact jump_eq x y i hV hC hξ hCi hξi n' (lt_of_lt_of_le h.2 le_top) (hmem _ h.1 hn)
    (pre_not_mem G x π y hcont hCo n' h.1)

end Psi

structure PathOK (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d) :
    Prop where
  cont : ∀ n, alive G x π y n →
    ContinuousOn (y n) {s | (stage G x π y n).time ≤ (s : ℝ≥0∞)}
  post : ∀ n, alive G x π y n → (stage G x π y n).time < ⊤ →
    y n (stage G x π y n).time.toNNReal = (stage G x π y n).post
  mem : ∀ n, alive G x π y n → (stage G x π y n).post ∈ G.S ∧
    (1 ≤ n → (stage G x π y n).pre ∈ G.S)
  lim : kbar G x π y = ⊤ → Tendsto (fun n => (stage G x π y n).time) atTop
    (𝓝 (⨆ n, (stage G x π y n).exitS))
  Sopen : IsOpen G.S
  Copen : ∀ j, IsOpen (π.C j)

section Structure

variable {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d}

lemma alive_succ_of {n : ℕ} (h1 : alive G x π y n)
    (h2 : (stage G x π y (n + 1)).time < (stage G x π y (n + 1)).exitS) :
    alive G x π y (n + 1) := by
  intro j hj
  rcases Nat.lt_or_ge j (n + 1) with hl | hl
  · exact h1 j (by omega)
  · obtain rfl : j = n + 1 := by omega
    exact h2

lemma exitS_gt (hp : PathOK G x π y) {n : ℕ} (ha : alive G x π y n) :
    (stage G x π y n).time < (stage G x π y (n + 1)).exitS := by
  have hfin : (stage G x π y n).time < ⊤ := lt_of_lt_of_le (ha n le_rfl) le_top
  set s0 := (stage G x π y n).time.toNNReal with hs0
  have hco : ((s0 : ℝ≥0) : ℝ≥0∞) = (stage G x π y n).time := ENNReal.coe_toNNReal hfin.ne
  have hc : ContinuousWithinAt (y n) (Set.Ici s0) s0 :=
    (hp.cont n ha s0 (by simp only [Set.mem_ofPred_eq]; rw [hco])).mono
      (fun s hs => by simp only [Set.mem_ofPred_eq]; rw [← hco]; exact_mod_cast hs)
  have hS : y n s0 ∈ G.S := by rw [hs0, hp.post n ha hfin]; exact (hp.mem n ha).1
  have hpre : y n ⁻¹' G.S ∈ 𝓝[≥] s0 := hc.preimage_mem_nhdsWithin (hp.Sopen.mem_nhds hS)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hpre
  have hle : (u : ℝ≥0∞) ≤ (stage G x π y (n + 1)).exitS := by
    rw [exitS_succ]
    unfold exitAfter
    refine le_iInf₂ fun s hs => ?_
    by_contra hlt
    push Not at hlt
    have h1 : s0 ≤ s := by
      have : ((s0 : ℝ≥0) : ℝ≥0∞) ≤ s := by rw [hco]; exact hs.1.le
      exact_mod_cast this
    have h2 : s < u := by exact_mod_cast hlt
    apply hs.2
    rw [path_eq_y G x π y n s (by rw [← hco]; exact_mod_cast h1)]
    exact hsub ⟨h1, h2⟩
  rw [← hco]
  exact lt_of_lt_of_le (by exact_mod_cast hu) hle

lemma time_lt_exitTime (hp : PathOK G x π y) {n : ℕ} (ha : alive G x π y n) :
    (stage G x π y n).time < exitTime G x π y := by
  unfold exitTime
  split_ifs with hk
  · exact lt_of_lt_of_le (ha n le_rfl) (le_iSup (fun m => (stage G x π y m).exitS) n)
  · have hK := (not_alive_succ_kbar G x π y hk).1
    have hn : n ≤ (kbar G x π y).toNat := by
      have h1 := (alive_iff G x π y n).1 ha
      have : (n : ℕ∞) ≤ ((kbar G x π y).toNat : ℕ∞) := by rwa [ENat.coe_toNat hk]
      exact_mod_cast this
    exact lt_of_le_of_lt (time_mono G x π y hn) (exitS_gt hp hK)

lemma exists_not_pA (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (T : ℝ≥0) : ∃ K, ¬ pA G x π y K T := by
  by_cases hk : kbar G x π y = ⊤
  · have he := hkfin hk
    unfold exitTime at he
    rw [if_pos hk] at he
    have hl := hp.lim hk
    rw [he] at hl
    obtain ⟨K, hK⟩ := (eventually_atTop.1 ((tendsto_order.1 hl).1 (T : ℝ≥0∞)
      ENNReal.coe_lt_top))
    exact ⟨K, fun h => absurd (hK K le_rfl) (not_lt.2 h.2.le)⟩
  · exact ⟨_, fun h => (not_alive_succ_kbar G x π y hk).2 h.1⟩

lemma pA_of_ge {T : ℝ≥0} {K : ℕ} (hK : ¬ pA G x π y K T) {n : ℕ} (hn : K ≤ n) :
    ¬ pA G x π y n T := fun h => hK (pA_mono G x π y T hn h)

lemma degenerate (hp : PathOK G x π y) (V : Player → State d → ℝ) (i : Player) {T : ℝ≥0}
    {n : ℕ} (h : pA G x π y n T) (hD : bT G x π y n T = aT G x π y n T) :
    ww G x π y V i T n = uu G x π y V i T n ∧ pA G x π y (n + 1) T := by
  refine ⟨by unfold ww uu; rw [hD], ?_⟩
  have h1 : ((bT G x π y n T : ℝ≥0) : ℝ≥0∞) = (aT G x π y n T : ℝ≥0∞) := by rw [hD]
  rw [bT_coe, aT_coe_of_pA G x π y T h] at h1
  have he := exitS_gt hp h.1
  have ht' : (stage G x π y (n + 1)).time ≤ (stage G x π y n).time := by
    by_contra hc
    push Not at hc
    have : (stage G x π y n).time <
        min (min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS) (T : ℝ≥0∞) :=
      lt_min (lt_min hc he) h.2
    rw [h1] at this
    exact lt_irrefl _ this
  have heq := le_antisymm ht' (time_le_succ G x π y n)
  refine ⟨alive_succ_of h.1 (by rw [heq]; exact he), by rw [heq]; exact h.2⟩

end Structure

section Sup

variable (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)

noncomputable def sampleF (n : ℕ) (q : ℚ) : ℝ≥0∞ :=
  if alive G x π y n ∧ (stage G x π y n).time < ((q : ℝ).toNNReal : ℝ≥0∞) ∧
      ((q : ℝ).toNNReal : ℝ≥0∞) < min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS
  then (‖y n (q : ℝ).toNNReal‖₊ : ℝ≥0∞) else 0

noncomputable def Spr : ℝ≥0∞ := ⨆ (n : ℕ) (q : ℚ), sampleF G x π y n q

variable {G x π y}

lemma sampleF_le_supNorm (hp : PathOK G x π y) (n : ℕ) (q : ℚ) :
    sampleF G x π y n q ≤ supNorm G x π y := by
  unfold sampleF
  split_ifs with h
  · obtain ⟨ha, h1, h2⟩ := h
    have hkn := (alive_iff G x π y n).1 ha
    have h2' : ((q : ℝ).toNNReal : ℝ≥0∞) < (stage G x π y (n + 1)).time :=
      lt_of_lt_of_le h2 (min_le_left _ _)
    have hctrl : ctrl G x π y (q : ℝ).toNNReal = y n (q : ℝ).toNNReal :=
      ctrl_eq G x π y n _ hkn h1.le (fun _ => h2')
    have hle : ((q : ℝ).toNNReal : ℝ≥0∞) ≤ exitTime G x π y := by
      by_cases hk : kbar G x π y = ⊤
      · unfold exitTime; rw [if_pos hk]
        exact le_trans (lt_of_lt_of_le h2 (min_le_right _ _)).le
          (le_iSup (fun m => (stage G x π y m).exitS) (n + 1))
      · by_cases hlt : (n : ℕ∞) < kbar G x π y
        · have ha1 : alive G x π y (n + 1) := by
            rw [alive_iff]; exact Order.add_one_le_of_lt hlt
          exact (lt_trans h2' (time_lt_exitTime hp ha1)).le
        · have hK : (kbar G x π y).toNat = n := by
            have := le_antisymm hkn (not_lt.1 hlt)
            rw [← this]; rfl
          unfold exitTime; rw [if_neg hk, hK]
          exact (lt_of_lt_of_le h2 (min_le_right _ _)).le
    rw [← hctrl]
    unfold supNorm
    exact le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : (s : ℝ≥0∞) ≤ exitTime G x π y) =>
      (‖ctrl G x π y s‖₊ : ℝ≥0∞)) (q : ℝ).toNNReal hle le_rfl
  · exact zero_le

lemma Spr_le_supNorm (hp : PathOK G x π y) : Spr G x π y ≤ supNorm G x π y :=
  iSup₂_le fun n q => sampleF_le_supNorm hp n q

lemma endpoint_bound (hp : PathOK G x π y) {T : ℝ≥0} {n : ℕ} (h : pA G x π y n T)
    (hlt : aT G x π y n T < bT G x π y n T) {s : ℝ≥0} (hs1 : aT G x π y n T ≤ s)
    (hs2 : s ≤ bT G x π y n T) :
    (‖y n s‖₊ : ℝ≥0∞) ≤ Spr G x π y ∧ y n s ∈ closure G.S := by
  set a := aT G x π y n T with ha_def
  set b := bT G x π y n T with hb_def
  have hac : ((a : ℝ≥0) : ℝ≥0∞) = (stage G x π y n).time := aT_coe_of_pA G x π y T h
  set D : Set ℝ≥0 := {r | a < r ∧ r < b ∧ ∃ q : ℚ, r = (q : ℝ).toNNReal} with hD
  have hDgood : ∀ r ∈ D, (‖y n r‖₊ : ℝ≥0∞) ≤ Spr G x π y ∧ y n r ∈ G.S := by
    rintro r ⟨h1, h2, q, rfl⟩
    have h1' : (stage G x π y n).time < ((q : ℝ).toNNReal : ℝ≥0∞) := by
      rw [← hac]; exact_mod_cast h1
    have hb' : ((b : ℝ≥0) : ℝ≥0∞) ≤
        min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS := by
      rw [hb_def, bT_coe]; exact min_le_left _ _
    have h2' : ((q : ℝ).toNNReal : ℝ≥0∞) <
        min (stage G x π y (n + 1)).time (stage G x π y (n + 1)).exitS :=
      lt_of_lt_of_le (by exact_mod_cast h2) hb'
    constructor
    · have : sampleF G x π y n q = (‖y n (q : ℝ).toNNReal‖₊ : ℝ≥0∞) := by
        unfold sampleF; rw [if_pos ⟨h.1, h1', h2'⟩]
      rw [← this]
      exact le_iSup₂_of_le (f := fun n q => sampleF G x π y n q) n q le_rfl
    · rw [← path_eq_y G x π y n _ h1'.le]
      exact mem_of_lt_exitAfter h1' (by rw [← exitS_succ]; exact lt_of_lt_of_le h2' (min_le_right _ _))
  have hcl : s ∈ closure D := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hab : (a : ℝ) < b := by exact_mod_cast hlt
    have hs1' : (a : ℝ) ≤ s := by exact_mod_cast hs1
    have hs2' : (s : ℝ) ≤ b := by exact_mod_cast hs2
    have hlohi : max (a : ℝ) ((s : ℝ) - ε) < min (b : ℝ) ((s : ℝ) + ε) := by
      apply max_lt
      · exact lt_min hab (by linarith)
      · exact lt_min (by linarith) (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
    have ha0 : (0 : ℝ) ≤ a := a.2
    have hq0 : (0 : ℝ) ≤ q := le_trans ha0 (le_trans (le_max_left _ _) hq1.le)
    refine ⟨(q : ℝ).toNNReal, ⟨?_, ?_, q, rfl⟩, ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]
      exact lt_of_le_of_lt (le_max_left _ _) hq1
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]
      exact lt_of_lt_of_le hq2 (min_le_left _ _)
    · rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_lt]
      constructor
      · linarith [lt_of_lt_of_le hq2 (min_le_right _ _)]
      · linarith [lt_of_le_of_lt (le_max_right _ _) hq1]
  have hsub : D ⊆ {s : ℝ≥0 | (stage G x π y n).time ≤ (s : ℝ≥0∞)} := by
    rintro r ⟨h1, -, -⟩
    simp only [Set.mem_ofPred_eq]; rw [← hac]; exact_mod_cast h1.le
  have hsmem : s ∈ {s : ℝ≥0 | (stage G x π y n).time ≤ (s : ℝ≥0∞)} := by
    simp only [Set.mem_ofPred_eq]; rw [← hac]; exact_mod_cast hs1
  have hcw : ContinuousWithinAt (y n) D s := (hp.cont n h.1 s hsmem).mono hsub
  have himg := hcw.mem_closure_image hcl
  constructor
  · by_cases hS : Spr G x π y = ⊤
    · rw [hS]; exact le_top
    · have hball : y n '' D ⊆ Metric.closedBall 0 (Spr G x π y).toReal := by
        rintro _ ⟨r, hr, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have := (hDgood r hr).1
        have h2 : ((‖y n r‖₊ : ℝ≥0) : ℝ≥0∞).toReal ≤ (Spr G x π y).toReal :=
          ENNReal.toReal_mono hS this
        simpa using h2
      have := (Metric.isClosed_closedBall.closure_subset_iff.2 hball) himg
      rw [Metric.mem_closedBall, dist_zero_right] at this
      rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by simpa using this)
  · exact closure_mono (by rintro _ ⟨r, hr, rfl⟩; exact (hDgood r hr).2) himg

end Sup

section Running

variable (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d) (i : Player)

noncomputable def gfun (s : ℝ) : ℝ := Real.exp (-G.ρ i * s) * G.f i (ctrl G x π y s.toNNReal)

variable {G x π y}

lemma Ioo_sub_before {a b : ℝ≥0} (hb : (b : ℝ≥0∞) ≤ exitTime G x π y) :
    Set.Ioo (a : ℝ) b ⊆ before (exitTime G x π y) := by
  intro s hs
  refine ⟨le_trans a.2 hs.1.le, lt_of_lt_of_le ?_ hb⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_trans a.2 hs.1.le) hs.2)).2 hs.2

lemma bT_le_exitTime (hp : PathOK G x π y) {T : ℝ≥0} {n : ℕ} (h : pA G x π y n T) :
    (bT G x π y n T : ℝ≥0∞) ≤ exitTime G x π y := by
  rw [bT_coe]
  by_cases ha : alive G x π y (n + 1)
  · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (time_lt_exitTime hp ha).le)
  · have hk : kbar G x π y = n := by
      have h1 := (alive_iff G x π y n).1 h.1
      have h2 : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ kbar G x π y := fun h' => ha ((alive_iff G x π y _).2 h')
      push Not at h2
      have : kbar G x π y ≤ n := by
        rw [Nat.cast_add, Nat.cast_one] at h2; exact Order.le_of_lt_add_one h2
      exact le_antisymm this h1
    have he : exitTime G x π y = (stage G x π y (n + 1)).exitS := by
      unfold exitTime
      rw [if_neg (by rw [hk]; exact ENat.coe_ne_top n), hk]; rfl
    rw [he]; exact le_trans (min_le_left _ _) (min_le_right _ _)

lemma II_eq (T : ℝ≥0) {n : ℕ} (h : pA G x π y n T) :
    II G x π y i T n = ∫ s in (aT G x π y n T : ℝ)..(bT G x π y n T : ℝ), gfun G x π y i s := by
  unfold II gfun
  have hab : (aT G x π y n T : ℝ) ≤ bT G x π y n T := by exact_mod_cast aT_le_bT G x π y T h
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (bT G x π y n T : ℝ) := by
    rw [ae_iff]; simp
  filter_upwards [hne] with s hs hmem
  rw [Set.uIoc_of_le hab] at hmem
  have hs2 : s < bT G x π y n T := lt_of_le_of_ne hmem.2 hs
  have hs0 : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hmem.1.le
  congr 2
  symm
  apply ctrl_eq G x π y n _ ((alive_iff G x π y n).1 h.1)
  · rw [← aT_coe_of_pA G x π y T h]
    have : aT G x π y n T ≤ s.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hmem.1.le
    exact_mod_cast this
  · intro _
    have h1 : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < (bT G x π y n T : ℝ≥0∞) := by
      have : s.toNNReal < bT G x π y n T := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]; exact hs2
      exact_mod_cast this
    rw [bT_coe] at h1
    exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_left _ _))

lemma intervalIntegrable_piece (hp : PathOK G x π y)
    (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y))) {T : ℝ≥0} {n : ℕ}
    (h : pA G x π y n T) :
    IntervalIntegrable (gfun G x π y i) volume (aT G x π y n T : ℝ) (bT G x π y n T : ℝ) := by
  have hab : (aT G x π y n T : ℝ) ≤ bT G x π y n T := by exact_mod_cast aT_le_bT G x π y T h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    integrableOn_Ioc_iff_integrableOn_Ioo' (by simp) (by simp)]
  exact hint.mono_set (Ioo_sub_before (bT_le_exitTime hp h))

lemma sum_II (hp : PathOK G x π y)
    (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y))) {T : ℝ≥0} (hT : 0 < T)
    (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), if pA G x π y n T then II G x π y i T n else 0) =
      ∫ s in (0 : ℝ)..(bT G x π y (Nat.findGreatest (fun n => pA G x π y n T) N) T : ℝ),
        gfun G x π y i s ∧
    IntervalIntegrable (gfun G x π y i) volume 0
      (bT G x π y (Nat.findGreatest (fun n => pA G x π y n T) N) T : ℝ) := by
  have h0 := pA_zero G x π y T hT
  have ha0 : (aT G x π y 0 T : ℝ) = 0 := by
    rw [aT_of_pA G x π y T h0, time_zero]; simp
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, if_pos h0,
      Nat.findGreatest_zero]
    rw [II_eq i T h0, ha0]
    refine ⟨rfl, ?_⟩
    have := intervalIntegrable_piece i hp hint h0
    rwa [ha0] at this
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.findGreatest_succ]
    by_cases h : pA G x π y (N + 1) T
    · have hN : Nat.findGreatest (fun n => pA G x π y n T) N = N :=
        Nat.findGreatest_eq (pA_anti G x π y T N h)
      rw [hN] at ih
      simp only [if_pos h]
      have hl : (bT G x π y N T : ℝ) = aT G x π y (N + 1) T := by
        rw [bT_of_pA_succ G x π y T h]
      have hi2 := intervalIntegrable_piece i hp hint h
      rw [← hl] at hi2
      rw [ih.1, II_eq i T h, ← hl]
      exact ⟨intervalIntegral.integral_add_adjacent_intervals ih.2 hi2, ih.2.trans hi2⟩
    · simp only [if_neg h, add_zero]
      exact ih

end Running

section Running2

variable {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d} (i : Player)

lemma alive_succ_of_lt {n : ℕ} (h : (n : ℕ∞) < kbar G x π y) : alive G x π y (n + 1) := by
  rw [alive_iff]; exact_mod_cast Order.add_one_le_of_lt h

lemma exitTime_of_last {n : ℕ} (ha : alive G x π y n) (hna : ¬ alive G x π y (n + 1)) :
    exitTime G x π y = (stage G x π y (n + 1)).exitS := by
  have hk : kbar G x π y = n := by
    have h1 := (alive_iff G x π y n).1 ha
    have h2 : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ kbar G x π y := fun h' => hna ((alive_iff G x π y _).2 h')
    push Not at h2
    have : kbar G x π y ≤ n := by
      rw [Nat.cast_add, Nat.cast_one] at h2; exact Order.le_of_lt_add_one h2
    exact le_antisymm this h1
  unfold exitTime
  rw [if_neg (by rw [hk]; exact ENat.coe_ne_top n), hk]; rfl

def Epiece (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d) (n : ℕ) :
    Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < exitTime G x π y ∧ (n : ℕ∞) ≤ kbar G x π y ∧
    (stage G x π y n).time ≤ ENNReal.ofReal s ∧
    ((n : ℕ∞) < kbar G x π y → ENNReal.ofReal s < (stage G x π y (n + 1)).time)}

lemma before_eq_iUnion (hp : PathOK G x π y) :
    before (exitTime G x π y) = ⋃ n, Epiece G x π y n := by
  ext s
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨h0, hs⟩
    obtain ⟨n, h1, h2, h3⟩ := exists_index G x π y s.toNNReal hp.lim hs
    exact ⟨n, h0, hs, h1, h2, h3⟩
  · rintro ⟨n, h0, hs, -⟩
    exact ⟨h0, hs⟩

lemma measurableSet_Epiece (n : ℕ) : MeasurableSet (Epiece G x π y n) := by
  unfold Epiece
  have h1 : MeasurableSet {s : ℝ | (0 : ℝ) ≤ s} := measurableSet_Ici
  have h2 : MeasurableSet {s : ℝ | ENNReal.ofReal s < exitTime G x π y} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have h3 : MeasurableSet {s : ℝ | (n : ℕ∞) ≤ kbar G x π y} := MeasurableSet.const _
  have h4 : MeasurableSet {s : ℝ | (stage G x π y n).time ≤ ENNReal.ofReal s} :=
    measurableSet_le measurable_const ENNReal.measurable_ofReal
  have h5 : MeasurableSet {s : ℝ | (n : ℕ∞) < kbar G x π y →
      ENNReal.ofReal s < (stage G x π y (n + 1)).time} := by
    by_cases hP : (n : ℕ∞) < kbar G x π y
    · simp only [hP, true_imp_iff]
      exact measurableSet_lt ENNReal.measurable_ofReal measurable_const
    · simp only [hP, false_imp_iff, Set.setOf_true, MeasurableSet.univ]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

lemma continuousOn_Epiece (hp : PathOK G x π y) (hf : ContinuousOn (G.f i) G.S) (n : ℕ) :
    ContinuousOn (gfun G x π y i) (Epiece G x π y n) := by
  have hcongr : ∀ s ∈ Epiece G x π y n, gfun G x π y i s =
      Real.exp (-G.ρ i * s) * G.f i (y n s.toNNReal) := by
    rintro s ⟨-, -, h1, h2, h3⟩
    unfold gfun
    rw [ctrl_eq G x π y n s.toNNReal h1 h2 h3]
  refine ContinuousOn.congr ?_ hcongr
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
  have hmaps : Set.MapsTo (fun s : ℝ => y n s.toNNReal) (Epiece G x π y n) G.S := by
    rintro s ⟨h0, hs, h1, h2, h3⟩
    have ha : alive G x π y n := (alive_iff G x π y n).2 h1
    have h2' : (stage G x π y n).time ≤ ((s.toNNReal : ℝ≥0) : ℝ≥0∞) := h2
    rcases lt_or_eq_of_le h2' with hlt | heq
    · simp only
      rw [← path_eq_y G x π y n _ h2']
      apply mem_of_lt_exitAfter hlt
      rw [← exitS_succ]
      by_cases hk : (n : ℕ∞) < kbar G x π y
      · exact lt_trans (h3 hk) ((alive_succ_of_lt hk) (n + 1) le_rfl)
      · have hna : ¬ alive G x π y (n + 1) := by
          intro h'
          have := (alive_iff G x π y _).1 h'
          apply hk
          exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) this
        rw [← exitTime_of_last ha hna]; exact hs
    · have hfin : (stage G x π y n).time < ⊤ := by rw [heq]; exact ENNReal.coe_lt_top
      have : s.toNNReal = (stage G x π y n).time.toNNReal := by rw [heq]; rfl
      simp only
      rw [this, hp.post n ha hfin]
      exact (hp.mem n ha).1
  refine hf.comp ?_ hmaps
  have ha' : ∀ s ∈ Epiece G x π y n, alive G x π y n := fun s hs => (alive_iff G x π y n).2 hs.2.2.1
  by_cases hE : (Epiece G x π y n).Nonempty
  · obtain ⟨s0, hs0⟩ := hE
    refine (hp.cont n (ha' s0 hs0)).comp continuous_real_toNNReal.continuousOn ?_
    rintro s ⟨-, -, -, h2, -⟩
    exact h2
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hE]; exact continuousOn_empty _

lemma integrableOn_g (hp : PathOK G x π y) (hf : ContinuousOn (G.f i) G.S)
    (hrun : runningAbs G x π y i < ⊤) :
    IntegrableOn (gfun G x π y i) (before (exitTime G x π y)) := by
  refine ⟨?_, ?_⟩
  · rw [before_eq_iUnion hp, aestronglyMeasurable_iUnion_iff]
    intro n
    exact (continuousOn_Epiece i hp hf n).aestronglyMeasurable (measurableSet_Epiece n)
  · rw [hasFiniteIntegral_iff_enorm]
    convert hrun using 1
    unfold runningAbs gfun
    congr 1
    funext s
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma integral_abs_eq (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y))) :
    ∫ s in before (exitTime G x π y), |gfun G x π y i s| = (runningAbs G x π y i).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun s => abs_nonneg _))
    hint.abs.aestronglyMeasurable]
  unfold runningAbs gfun
  congr 2
  funext s
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]

lemma abs_integral_le (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y)))
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) ≤ exitTime G x π y) :
    |∫ s in (0 : ℝ)..(β : ℝ), gfun G x π y i s| ≤ (runningAbs G x π y i).toReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg β), integral_Ioc_eq_integral_Ioo,
    ← integral_abs_eq i hint]
  have hsub := Ioo_sub_before (a := 0) hβ
  simp only [NNReal.coe_zero] at hsub
  calc |∫ s in Set.Ioo (0 : ℝ) β, gfun G x π y i s|
      ≤ ∫ s in Set.Ioo (0 : ℝ) β, |gfun G x π y i s| := abs_integral_le_integral_abs
    _ ≤ ∫ s in before (exitTime G x π y), |gfun G x π y i s| :=
        setIntegral_mono_set hint.abs (Eventually.of_forall (fun s => abs_nonneg _))
          (Eventually.of_forall hsub)

lemma tendsto_running (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y))) :
    Tendsto (fun M : ℕ => ∫ s in (0 : ℝ)..((min (exitTime G x π y)
        (((M : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞)).toNNReal : ℝ), gfun G x π y i s) atTop
      (𝓝 (∫ s in before (exitTime G x π y), gfun G x π y i s)) := by
  by_cases he : exitTime G x π y = ⊤
  · have hb : before (exitTime G x π y) = Set.Ici 0 := by
      ext s; simp [before, he]
    rw [hb, integral_Ici_eq_integral_Ioi]
    have hint' : IntegrableOn (gfun G x π y i) (Set.Ioi 0) :=
      hint.mono_set (by rw [hb]; exact Set.Ioi_subset_Ici_self)
    have := intervalIntegral_tendsto_integral_Ioi 0 hint'
      (b := fun M : ℕ => ((M : ℝ) + 1)) (l := atTop)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr (fun M => ?_)
    rw [he, min_eq_right le_top, ENNReal.toNNReal_coe]
    push_cast; rfl
  · have hb : before (exitTime G x π y) = Set.Ico 0 (exitTime G x π y).toReal := by
      ext s
      simp only [before, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0 he).1 h1⟩
      · rintro ⟨h0, h1⟩; exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0 he).2 h1⟩
    obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, (exitTime G x π y).toReal ≤ M0 := exists_nat_ge _
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M0, fun M hM => ?_⟩)
    have hle : exitTime G x π y ≤ (((M : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal he, ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      have : (M0 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    dsimp only
    rw [min_eq_left hle, hb, integral_Ico_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    rfl

end Running2

section Jumps

variable {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d}

lemma count_eta (j : Player) (c : ℕ) (hc : 1 ≤ c)
    (hlt : interTime G x π y j c < exitTime G x π y) :
    count G x π y j (eta G x π y j c) = c := by
  have hcI := (eta_spec G x π y j c hc hlt).1
  have hl : ∃ l : ℕ, (l : ℕ∞) ≤ kbar G x π y ∧ c ≤ count G x π y j l := by
    by_contra hno
    push Not at hno
    have : kbarI G x π y j ≤ ((c - 1 : ℕ) : ℕ∞) := by
      unfold kbarI
      refine iSup₂_le fun l hl => ?_
      have := hno l hl
      exact_mod_cast (by omega : count G x π y j l ≤ c - 1)
    have := le_trans hcI this
    have : c ≤ c - 1 := by exact_mod_cast this
    omega
  obtain ⟨l, -, hcl⟩ := hl
  have hex : ∃ l', c ≤ count G x π y j l' := ⟨l, hcl⟩
  set l' := Nat.find hex with hl'
  have hl'spec : c ≤ count G x π y j l' := Nat.find_spec hex
  have hl'0 : l' ≠ 0 := by
    intro h0; rw [h0, count_zero] at hl'spec; omega
  have hl'eq : count G x π y j l' = c := by
    have hmin := Nat.find_min hex (show l' - 1 < l' by omega)
    push Not at hmin
    have := count_succ G x π y j (l' - 1)
    rw [show l' - 1 + 1 = l' by omega] at this
    split_ifs at this <;> omega
  exact Nat.sInf_mem (⟨l', hl'eq⟩ : {j' | count G x π y j j' = c}.Nonempty)

lemma reindex (hp : PathOK G x π y) {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (j : Player) (φ : ℕ → α) :
    (∑' n, if 1 ≤ n ∧ alive G x π y n ∧ (stage G x π y n).mover = j then φ n else 0) =
      ∑' c, if 1 ≤ c ∧ interTime G x π y j c < exitTime G x π y then
        φ (eta G x π y j c) else 0 := by
  have hcond : ∀ c, (if 1 ≤ c ∧ interTime G x π y j c < exitTime G x π y then
      φ (eta G x π y j c) else 0) ≠ 0 →
      1 ≤ c ∧ interTime G x π y j c < exitTime G x π y := by
    intro c hc
    by_contra h
    exact hc (if_neg h)
  apply tsum_eq_tsum_of_ne_zero_bij (fun c => eta G x π y j c.1)
  · rintro ⟨c1, h1⟩ ⟨c2, h2⟩ heq
    have h1' := hcond c1 h1
    have h2' := hcond c2 h2
    simp only at heq
    apply Subtype.ext
    show c1 = c2
    rw [← count_eta j c1 h1'.1 h1'.2, ← count_eta j c2 h2'.1 h2'.2, heq]
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    have hn' : 1 ≤ n ∧ alive G x π y n ∧ (stage G x π y n).mover = j := by
      by_contra h
      exact hn (if_neg h)
    obtain ⟨h1, ha, hm⟩ := hn'
    have hc : ((count G x π y j n : ℕ) : ℕ∞) ≤ kbarI G x π y j :=
      le_iSup₂ (f := fun (l : ℕ) (_ : (l : ℕ∞) ≤ kbar G x π y) => (count G x π y j l : ℕ∞))
        n ((alive_iff G x π y n).1 ha)
    have heta := eta_eq G x π y j n hm h1
    have hT : interTime G x π y j (count G x π y j n) = (stage G x π y n).time := by
      unfold interTime; rw [if_pos hc, heta]
    have hgood : 1 ≤ count G x π y j n ∧
        interTime G x π y j (count G x π y j n) < exitTime G x π y :=
      ⟨count_pos G x π y j n hm h1, by rw [hT]; exact time_lt_exitTime hp ha⟩
    refine ⟨⟨count G x π y j n, ?_⟩, heta⟩
    simp only [Function.mem_support]
    rw [if_pos hgood, heta]
    rw [if_pos ⟨h1, ha, hm⟩] at hn
    exact hn
  · rintro ⟨c, hc⟩
    have hc' := hcond c hc
    obtain ⟨-, he1, hek, hmov, -⟩ := eta_spec G x π y j c hc'.1 hc'.2
    simp only
    rw [if_pos ⟨he1, (alive_iff G x π y _).2 hek, hmov⟩, if_pos hc']

variable (i : Player)

noncomputable def phi (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
    (i : Player) (n : ℕ) : ℝ :=
  Real.exp (-G.ρ i * (stage G x π y n).time.toReal) * jumpPay G x π y i n

lemma cost_term (hp : PathOK G x π y) (c : ℕ) :
    (if 1 ≤ c ∧ interTime G x π y i c < exitTime G x π y then
      disc (G.ρ i) (interTime G x π y i c) *
        G.cost i (preState G x π y i c) (impulse G x π y i c) else 0) =
    if 1 ≤ c ∧ interTime G x π y i c < exitTime G x π y then
      phi G x π y i (eta G x π y i c) else 0 := by
  split_ifs with h
  · obtain ⟨hcI, -, -, hmov, hIT⟩ := eta_spec G x π y i c h.1 h.2
    have hne : interTime G x π y i c ≠ ⊤ := ne_top_of_lt h.2
    unfold phi jumpPay disc impulse
    rw [if_neg hne, if_pos hmov, if_pos hcI, hIT]
    rfl
  · rfl

lemma gain_term (hp : PathOK G x π y) (c : ℕ) :
    (if 1 ≤ c ∧ interTime G x π y i.other c < exitTime G x π y then
      disc (G.ρ i) (interTime G x π y i.other c) *
        G.gain i (preState G x π y i.other c) (impulse G x π y i.other c) else 0) =
    if 1 ≤ c ∧ interTime G x π y i.other c < exitTime G x π y then
      phi G x π y i (eta G x π y i.other c) else 0 := by
  split_ifs with h
  · obtain ⟨hcI, -, -, hmov, hIT⟩ := eta_spec G x π y i.other c h.1 h.2
    have hne : interTime G x π y i.other c ≠ ⊤ := ne_top_of_lt h.2
    have hmi : (stage G x π y (eta G x π y i.other c)).mover ≠ i := by
      rw [hmov]; cases i <;> simp [Player.other]
    unfold phi jumpPay disc impulse
    rw [if_neg hne, if_neg hmi, if_pos hcI, hIT]
    rfl
  · rfl

noncomputable def qj (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
    (i j : Player) (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ alive G x π y n ∧ (stage G x π y n).mover = j then phi G x π y i n else 0

noncomputable def qinf (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
    (i : Player) (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ alive G x π y n then phi G x π y i n else 0

lemma qinf_eq (n : ℕ) : qinf G x π y i n = qj G x π y i i n + qj G x π y i i.other n := by
  unfold qinf qj
  by_cases h : 1 ≤ n ∧ alive G x π y n
  · rw [if_pos h]
    by_cases hm : (stage G x π y n).mover = i
    · have : (stage G x π y n).mover ≠ i.other := by rw [hm]; cases i <;> simp [Player.other]
      rw [if_pos ⟨h.1, h.2, hm⟩, if_neg (fun h' => this h'.2.2), add_zero]
    · rw [if_neg (fun h' => hm h'.2.2), if_pos ⟨h.1, h.2, eq_other_of_ne hm⟩, zero_add]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.1, h'.2.1⟩),
      add_zero]

lemma cost_tsum (hp : PathOK G x π y) :
    (∑' c : ℕ, if 1 ≤ c ∧ interTime G x π y i c < exitTime G x π y then
      disc (G.ρ i) (interTime G x π y i c) *
        G.cost i (preState G x π y i c) (impulse G x π y i c) else 0) =
    ∑' n, qj G x π y i i n := by
  simp_rw [cost_term i hp]
  unfold qj
  exact (reindex hp i (phi G x π y i)).symm

lemma gain_tsum (hp : PathOK G x π y) :
    (∑' c : ℕ, if 1 ≤ c ∧ interTime G x π y i.other c < exitTime G x π y then
      disc (G.ρ i) (interTime G x π y i.other c) *
        G.gain i (preState G x π y i.other c) (impulse G x π y i.other c) else 0) =
    ∑' n, qj G x π y i i.other n := by
  simp_rw [gain_term i hp]
  unfold qj
  exact (reindex hp i.other (phi G x π y i)).symm

lemma costAbs_eq (hp : PathOK G x π y) :
    costAbs G x π y i = ∑' n, ENNReal.ofReal |qj G x π y i i n| := by
  have h1 : costAbs G x π y i = ∑' c : ℕ, ENNReal.ofReal |if 1 ≤ c ∧
      interTime G x π y i c < exitTime G x π y then
      disc (G.ρ i) (interTime G x π y i c) *
        G.cost i (preState G x π y i c) (impulse G x π y i c) else 0| := by
    unfold costAbs
    congr 1; funext c
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ disc (G.ρ i) (interTime G x π y i c) by
        unfold disc; split_ifs <;> positivity)]
    · simp
  rw [h1]
  simp_rw [cost_term i hp]
  have h2 : ∀ c, ENNReal.ofReal |if 1 ≤ c ∧ interTime G x π y i c < exitTime G x π y then
      phi G x π y i (eta G x π y i c) else 0| =
      if 1 ≤ c ∧ interTime G x π y i c < exitTime G x π y then
      ENNReal.ofReal |phi G x π y i (eta G x π y i c)| else 0 := by
    intro c; split_ifs <;> simp
  simp_rw [h2]
  have h3 : ∀ n, ENNReal.ofReal |qj G x π y i i n| =
      if 1 ≤ n ∧ alive G x π y n ∧ (stage G x π y n).mover = i then
      ENNReal.ofReal |phi G x π y i n| else 0 := by
    intro n; unfold qj; split_ifs <;> simp
  simp_rw [h3]
  exact (reindex hp i (fun n => ENNReal.ofReal |phi G x π y i n|)).symm

lemma gainAbs_eq (hp : PathOK G x π y) :
    gainAbs G x π y i = ∑' n, ENNReal.ofReal |qj G x π y i i.other n| := by
  have h1 : gainAbs G x π y i = ∑' c : ℕ, ENNReal.ofReal |if 1 ≤ c ∧
      interTime G x π y i.other c < exitTime G x π y then
      disc (G.ρ i) (interTime G x π y i.other c) *
        G.gain i (preState G x π y i.other c) (impulse G x π y i.other c) else 0| := by
    unfold gainAbs
    congr 1; funext c
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ disc (G.ρ i) (interTime G x π y i.other c) by
        unfold disc; split_ifs <;> positivity)]
    · simp
  rw [h1]
  simp_rw [gain_term i hp]
  have h2 : ∀ c, ENNReal.ofReal |if 1 ≤ c ∧ interTime G x π y i.other c < exitTime G x π y then
      phi G x π y i (eta G x π y i.other c) else 0| =
      if 1 ≤ c ∧ interTime G x π y i.other c < exitTime G x π y then
      ENNReal.ofReal |phi G x π y i (eta G x π y i.other c)| else 0 := by
    intro c; split_ifs <;> simp
  simp_rw [h2]
  have h3 : ∀ n, ENNReal.ofReal |qj G x π y i i.other n| =
      if 1 ≤ n ∧ alive G x π y n ∧ (stage G x π y n).mover = i.other then
      ENNReal.ofReal |phi G x π y i n| else 0 := by
    intro n; unfold qj; split_ifs <;> simp
  simp_rw [h3]
  exact (reindex hp i.other (fun n => ENNReal.ofReal |phi G x π y i n|)).symm

lemma summable_of_ofReal {f : ℕ → ℝ} (h : ∑' n, ENNReal.ofReal |f n| < ⊤) :
    Summable f ∧ ∑' n, |f n| = (∑' n, ENNReal.ofReal |f n|).toReal := by
  have h1 : Summable (fun n => (ENNReal.ofReal |f n|).toReal) := ENNReal.summable_toReal h.ne
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)] at h1
  refine ⟨h1.of_abs, ?_⟩
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]

lemma jumps_tsum (hp : PathOK G x π y) (hc : costAbs G x π y i < ⊤)
    (hg : gainAbs G x π y i < ⊤) :
    Summable (fun n => |qinf G x π y i n|) ∧
    ∑' n, |qinf G x π y i n| ≤ (costAbs G x π y i).toReal + (gainAbs G x π y i).toReal ∧
    ∑' n, qinf G x π y i n =
      (∑' c : ℕ, if 1 ≤ c ∧ interTime G x π y i c < exitTime G x π y then
        disc (G.ρ i) (interTime G x π y i c) *
          G.cost i (preState G x π y i c) (impulse G x π y i c) else 0) +
      (∑' c : ℕ, if 1 ≤ c ∧ interTime G x π y i.other c < exitTime G x π y then
        disc (G.ρ i) (interTime G x π y i.other c) *
          G.gain i (preState G x π y i.other c) (impulse G x π y i.other c) else 0) := by
  rw [costAbs_eq i hp] at hc ⊢
  rw [gainAbs_eq i hp] at hg ⊢
  obtain ⟨s1, e1⟩ := summable_of_ofReal hc
  obtain ⟨s2, e2⟩ := summable_of_ofReal hg
  have hle : ∀ n, |qinf G x π y i n| ≤ |qj G x π y i i n| + |qj G x π y i i.other n| := by
    intro n; rw [qinf_eq]; exact abs_add_le _ _
  have hs : Summable (fun n => |qinf G x π y i n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hle (s1.abs.add s2.abs)
  refine ⟨hs, ?_, ?_⟩
  · rw [← e1, ← e2, ← s1.abs.tsum_add s2.abs]
    exact hs.tsum_le_tsum hle (s1.abs.add s2.abs)
  · rw [cost_tsum i hp, gain_tsum i hp, ← s1.tsum_add s2]
    exact tsum_congr (qinf_eq i)

lemma qq_eq (T : ℝ≥0) (n : ℕ) :
    qq G x π y i T n = if pA G x π y n T ∧ 1 ≤ n then phi G x π y i n else 0 := by
  unfold qq phi
  split_ifs with h
  · rw [aT_of_pA G x π y T h.1, ENNReal.coe_toNNReal_eq_toReal]
  · rfl

lemma abs_qq_le (T : ℝ≥0) (n : ℕ) : |qq G x π y i T n| ≤ |qinf G x π y i n| := by
  rw [qq_eq]; unfold qinf
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.2, h1.1.1⟩ h2
  · simp
  · simp

lemma tendsto_qq (n : ℕ) :
    Tendsto (fun M : ℕ => qq G x π y i ((M : ℝ≥0) + 1) n) atTop (𝓝 (qinf G x π y i n)) := by
  apply tendsto_const_nhds.congr'
  by_cases ha : alive G x π y n
  · have hfin : (stage G x π y n).time < ⊤ := lt_of_lt_of_le (ha n le_rfl) le_top
    obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, (stage G x π y n).time.toReal ≤ M0 := exists_nat_ge _
    refine eventually_atTop.2 ⟨M0, fun M hM => ?_⟩
    have hT : (stage G x π y n).time < (((M : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_coe_nnreal]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      push_cast
      have : (M0 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    dsimp only
    rw [qq_eq]; unfold qinf
    by_cases h1 : 1 ≤ n
    · rw [if_pos (show 1 ≤ n ∧ alive G x π y n from ⟨h1, ha⟩),
        if_pos (show pA G x π y n _ ∧ 1 ≤ n from ⟨⟨ha, hT⟩, h1⟩)]
    · rw [if_neg (show ¬ (1 ≤ n ∧ alive G x π y n) from fun h => h1 h.1),
        if_neg (show ¬ (pA G x π y n _ ∧ 1 ≤ n) from fun h => h1 h.2)]
  · refine Eventually.of_forall (fun M => ?_)
    dsimp only
    rw [qq_eq]; unfold qinf
    rw [if_neg (fun h => ha h.2), if_neg (fun h => ha h.1.1)]

end Jumps

section Last

variable (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d)
  (V : Player → State d → ℝ) (i : Player)

noncomputable def lastIdx (T : ℝ≥0) : ℕ :=
  if h : ∃ K, ¬ pA G x π y K T then Nat.findGreatest (fun n => pA G x π y n T) (Nat.find h)
  else 0

noncomputable def Rinf (T : ℝ≥0) : ℝ :=
  (∫ s in (0 : ℝ)..((min (exitTime G x π y) (T : ℝ≥0∞)).toNNReal : ℝ), gfun G x π y i s)
    + (∑' n, qq G x π y i T n) + ww G x π y V i T (lastIdx G x π y T)

variable {G x π y V}

lemma last_unique {T : ℝ≥0} {a b : ℕ} (ha : pA G x π y a T) (ha1 : ¬ pA G x π y (a + 1) T)
    (hb : pA G x π y b T) (hb1 : ¬ pA G x π y (b + 1) T) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ha1 (pA_mono G x π y T (by omega) hb)
  · exact hb1 (pA_mono G x π y T (by omega) ha)

lemma fG_spec {T : ℝ≥0} (hT : 0 < T) {K : ℕ} (hK : ¬ pA G x π y K T) {N : ℕ} (hN : K ≤ N) :
    pA G x π y (Nat.findGreatest (fun n => pA G x π y n T) N) T ∧
      ¬ pA G x π y (Nat.findGreatest (fun n => pA G x π y n T) N + 1) T := by
  refine ⟨Nat.findGreatest_spec (P := fun n => pA G x π y n T) (Nat.zero_le N) (pA_zero G x π y T hT), ?_⟩
  by_cases h : Nat.findGreatest (fun n => pA G x π y n T) N + 1 ≤ N
  · exact Nat.findGreatest_is_greatest (P := fun n => pA G x π y n T) (by omega) h
  · exact pA_of_ge hK (by omega)

lemma lastIdx_spec {T : ℝ≥0} (hT : 0 < T) (h : ∃ K, ¬ pA G x π y K T) :
    pA G x π y (lastIdx G x π y T) T ∧ ¬ pA G x π y (lastIdx G x π y T + 1) T := by
  unfold lastIdx
  rw [dif_pos h]
  exact fG_spec hT (Nat.find_spec h) le_rfl

lemma fG_eq_lastIdx {T : ℝ≥0} (hT : 0 < T) {K : ℕ} (hK : ¬ pA G x π y K T) {N : ℕ}
    (hN : K ≤ N) : Nat.findGreatest (fun n => pA G x π y n T) N = lastIdx G x π y T := by
  obtain ⟨h1, h2⟩ := fG_spec hT hK hN
  obtain ⟨h3, h4⟩ := lastIdx_spec hT ⟨K, hK⟩
  exact last_unique h1 h2 h3 h4

lemma last_bT (hp : PathOK G x π y) {T : ℝ≥0} {l : ℕ} (h : pA G x π y l T)
    (h1 : ¬ pA G x π y (l + 1) T) :
    (bT G x π y l T : ℝ≥0∞) = min (exitTime G x π y) T := by
  rw [bT_coe]
  by_cases ha : alive G x π y (l + 1)
  · have hTle : (T : ℝ≥0∞) ≤ (stage G x π y (l + 1)).time := by
      by_contra hc; push Not at hc; exact h1 ⟨ha, hc⟩
    have he := ha (l + 1) le_rfl
    have hx := time_lt_exitTime hp ha
    rw [min_eq_right (le_min hTle (le_trans hTle he.le)),
      min_eq_right (le_trans hTle hx.le)]
  · have h2 := exitS_le_time_of_not_alive G x π y l h.1 ha
    rw [exitTime_of_last h.1 ha, min_eq_right h2]

lemma Rem_eq_Rinf (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y))) {T : ℝ≥0}
    (hT : 0 < T) : ∃ K, ∀ N ≥ K, Rem G x π y V i T N = Rinf G x π y V i T := by
  obtain ⟨K, hK⟩ := exists_not_pA hp hkfin T
  refine ⟨K, fun N hN => ?_⟩
  have hfg := fG_eq_lastIdx hT hK hN
  obtain ⟨hl1, hl2⟩ := lastIdx_spec hT ⟨K, hK⟩
  have hb : bT G x π y (lastIdx G x π y T) T = (min (exitTime G x π y) (T : ℝ≥0∞)).toNNReal := by
    rw [← last_bT hp hl1 hl2, ENNReal.toNNReal_coe]
  unfold Rem Rinf
  rw [(sum_II i hp hint hT N).1, hfg, hb]
  congr 2
  symm
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  unfold qq
  rw [if_neg (fun h' => pA_of_ge hK (by omega) h'.1)]

end Last

section Bounds

variable {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d}
  {V : Player → State d → ℝ} (i : Player)

noncomputable def Bv (c : ℝ) (p : ℕ) (G : Game d k) (x : State d) (π : Profile G)
    (y : ℕ → ℝ≥0 → State d) : ℝ := max c 0 * (1 + (Spr G x π y).toReal ^ p)

lemma V_bound {c : ℝ} {p : ℕ} (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p))
    (hS : Spr G x π y < ⊤) {z : State d} (hz : z ∈ closure G.S)
    (hn : (‖z‖₊ : ℝ≥0∞) ≤ Spr G x π y) : |V i z| ≤ Bv c p G x π y := by
  have h1 : ‖z‖ ≤ (Spr G x π y).toReal := by
    have := ENNReal.toReal_mono hS.ne hn
    simpa using this
  have h2 : ‖z‖ ^ p ≤ (Spr G x π y).toReal ^ p := pow_le_pow_left₀ (norm_nonneg _) h1 p
  calc |V i z| ≤ c * (1 + ‖z‖ ^ p) := hpoly z hz
    _ ≤ max c 0 * (1 + ‖z‖ ^ p) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max c 0 * (1 + (Spr G x π y).toReal ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

lemma exp_mul_bound {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ≥0) (v B : ℝ) (hv : |v| ≤ B) :
    |Real.exp (-ρ * s) * v| ≤ B := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-ρ * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (s : ℝ) := s.2
    nlinarith
  calc Real.exp (-ρ * s) * |v| ≤ 1 * |v| :=
        mul_le_mul_of_nonneg_right this (abs_nonneg _)
    _ ≤ B := by linarith

lemma good_bounds (hp : PathOK G x π y) (hρ : 0 < G.ρ i) {c : ℝ} {p : ℕ}
    (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p)) (hS : Spr G x π y < ⊤)
    {T : ℝ≥0} {n : ℕ} (h : pA G x π y n T) (hlt : aT G x π y n T < bT G x π y n T) :
    |ww G x π y V i T n| ≤ Bv c p G x π y ∧ |uu G x π y V i T n| ≤ Bv c p G x π y := by
  constructor
  · obtain ⟨h1, h2⟩ := endpoint_bound hp h hlt hlt.le le_rfl
    exact exp_mul_bound hρ _ _ _ (V_bound i hpoly hS h2 h1)
  · obtain ⟨h1, h2⟩ := endpoint_bound hp h hlt le_rfl hlt.le
    exact exp_mul_bound hρ _ _ _ (V_bound i hpoly hS h2 h1)

lemma sum_abs_qq_le (hp : PathOK G x π y) (hc : costAbs G x π y i < ⊤)
    (hg : gainAbs G x π y i < ⊤) (T : ℝ≥0) (K : ℕ) :
    ∑ m ∈ Finset.range K, |qq G x π y i T m| ≤
      (costAbs G x π y i).toReal + (gainAbs G x π y i).toReal := by
  obtain ⟨hs, hle, -⟩ := jumps_tsum i hp hc hg
  calc ∑ m ∈ Finset.range K, |qq G x π y i T m|
      ≤ ∑ m ∈ Finset.range K, |qinf G x π y i m| :=
        Finset.sum_le_sum (fun m _ => abs_qq_le i T m)
    _ ≤ ∑' m, |qinf G x π y i m| := hs.sum_le_tsum _ (fun m _ => abs_nonneg _)
    _ ≤ _ := hle

end Bounds

section Pathwise

variable {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d}
  {V : Player → State d → ℝ} (i : Player)

lemma identity (hpost : ∀ n, alive G x π y n → (stage G x π y n).time < ⊤ →
      y n (stage G x π y n).time.toNNReal = (stage G x π y n).post)
    {T : ℝ≥0} (hT : 0 < T) (N : ℕ) :
    V i x = (∑ n ∈ Finset.range (N + 1), pieceVal G x π y (V i) (G.f i) (G.ρ i) n T)
      + (∑ n ∈ Finset.range (N + 1), if pA G x π y n T ∧ 1 ≤ n then
          cc G x π y V i T n - uu G x π y V i T n - qq G x π y i T n else 0)
      + Rem G x π y V i T N := by
  have h := telescope (fun n => pA G x π y n T) (pA_zero G x π y T hT) (pA_anti G x π y T)
    (uu G x π y V i T) (ww G x π y V i T) (cc G x π y V i T) (qq G x π y i T)
    (II G x π y i T) (ww_link G x π y V i T) N
  rw [uu_zero G x π y V i T hpost hT] at h
  have h1 : ∀ n, pieceVal G x π y (V i) (G.f i) (G.ρ i) n T =
      if pA G x π y n T then uu G x π y V i T n - ww G x π y V i T n - II G x π y i T n
      else 0 := by
    intro n; rfl
  have h2 : ∀ n, (if pA G x π y n T ∧ 1 ≤ n then qq G x π y i T n else 0) =
      qq G x π y i T n := by
    intro n; unfold qq; split_ifs <;> rfl
  simp_rw [h1]
  simp_rw [h2] at h
  unfold Rem
  linarith

variable {c : ℝ} {p : ℕ}

lemma ww_lower (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (hρ : 0 < G.ρ i) (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p))
    (hS : Spr G x π y < ⊤) (hc : costAbs G x π y i < ⊤) (hg : gainAbs G x π y i < ⊤)
    {T : ℝ≥0} (hΨ : ∀ n, pA G x π y n T → 1 ≤ n →
      uu G x π y V i T n + qq G x π y i T n ≤ cc G x π y V i T n)
    {n : ℕ} (hn : pA G x π y n T) :
    -Bv c p G x π y - ((costAbs G x π y i).toReal + (gainAbs G x π y i).toReal) ≤
      ww G x π y V i T n := by
  obtain ⟨K, hK⟩ := exists_not_pA hp hkfin T
  have := chain (fun n => pA G x π y n T) (fun n => bT G x π y n T = aT G x π y n T)
    (pA_anti G x π y T) (uu G x π y V i T) (ww G x π y V i T) (cc G x π y V i T)
    (qq G x π y i T) (Bv c p G x π y) K hK (ww_link G x π y V i T) hΨ
    (fun n h hD => degenerate hp V i h hD)
    (fun n h hD => by
      have hlt : aT G x π y n T < bT G x π y n T :=
        lt_of_le_of_ne (aT_le_bT G x π y T h) (Ne.symm hD)
      obtain ⟨h1, h2⟩ := good_bounds i hp hρ hpoly hS h hlt
      exact ⟨neg_le_of_abs_le h1, neg_le_of_abs_le h2⟩) n hn
  have h2 := sum_abs_qq_le i hp hc hg T K
  linarith

lemma ww_upper (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (hρ : 0 < G.ρ i) (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p))
    (hS : Spr G x π y < ⊤) (hc : costAbs G x π y i < ⊤) (hg : gainAbs G x π y i < ⊤)
    {T : ℝ≥0} (hΨ : ∀ n, pA G x π y n T → 1 ≤ n →
      uu G x π y V i T n + qq G x π y i T n = cc G x π y V i T n)
    {n : ℕ} (hn : pA G x π y n T) :
    ww G x π y V i T n ≤
      Bv c p G x π y + ((costAbs G x π y i).toReal + (gainAbs G x π y i).toReal) := by
  obtain ⟨K, hK⟩ := exists_not_pA hp hkfin T
  have := chain (fun n => pA G x π y n T) (fun n => bT G x π y n T = aT G x π y n T)
    (pA_anti G x π y T) (fun n => -uu G x π y V i T n) (fun n => -ww G x π y V i T n)
    (fun n => -cc G x π y V i T n) (fun n => -qq G x π y i T n) (Bv c p G x π y) K hK
    (fun n h => by simp only [ww_link G x π y V i T n h])
    (fun n h h1 => by have := hΨ n h h1; linarith)
    (fun n h hD => by
      obtain ⟨h1, h2⟩ := degenerate hp V i h hD
      exact ⟨by simp only [h1], h2⟩)
    (fun n h hD => by
      have hlt : aT G x π y n T < bT G x π y n T :=
        lt_of_le_of_ne (aT_le_bT G x π y T h) (Ne.symm hD)
      obtain ⟨h1, h2⟩ := good_bounds i hp hρ hpoly hS h hlt
      simp only [neg_le_neg_iff]
      exact ⟨le_of_abs_le h1, le_of_abs_le h2⟩) n hn
  have h2 := sum_abs_qq_le i hp hc hg T K
  simp only [abs_neg] at this
  linarith

noncomputable def Bd (c : ℝ) (p : ℕ) (G : Game d k) (x : State d) (π : Profile G)
    (y : ℕ → ℝ≥0 → State d) (i : Player) : ℝ :=
  (runningAbs G x π y i).toReal + 2 * ((costAbs G x π y i).toReal + (gainAbs G x π y i).toReal)
    + Bv c p G x π y

lemma Rem_parts (hp : PathOK G x π y) (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y)))
    (hc : costAbs G x π y i < ⊤) (hg : gainAbs G x π y i < ⊤) {T : ℝ≥0} (hT : 0 < T) (N : ℕ) :
    |Rem G x π y V i T N - ww G x π y V i T (Nat.findGreatest (fun n => pA G x π y n T) N)| ≤
      (runningAbs G x π y i).toReal + ((costAbs G x π y i).toReal + (gainAbs G x π y i).toReal) := by
  have hl := Nat.findGreatest_spec (P := fun n => pA G x π y n T) (Nat.zero_le N)
    (pA_zero G x π y T hT)
  unfold Rem
  rw [(sum_II i hp hint hT N).1]
  have h1 := abs_integral_le i hint (bT_le_exitTime hp hl)
  have h2 : |∑ n ∈ Finset.range (N + 1), qq G x π y i T n| ≤
      (costAbs G x π y i).toReal + (gainAbs G x π y i).toReal :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (sum_abs_qq_le i hp hc hg T (N + 1))
  have : ∀ a b w : ℝ, a + b + w - w = a + b := fun a b w => by ring
  rw [this]
  exact le_trans (abs_add_le _ _) (by linarith)

lemma Rem_lower (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y)))
    (hρ : 0 < G.ρ i) (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p))
    (hS : Spr G x π y < ⊤) (hc : costAbs G x π y i < ⊤) (hg : gainAbs G x π y i < ⊤)
    {T : ℝ≥0} (hT : 0 < T) (hΨ : ∀ n, pA G x π y n T → 1 ≤ n →
      uu G x π y V i T n + qq G x π y i T n ≤ cc G x π y V i T n) (N : ℕ) :
    -Bd c p G x π y i ≤ Rem G x π y V i T N := by
  have hl := Nat.findGreatest_spec (P := fun n => pA G x π y n T) (Nat.zero_le N)
    (pA_zero G x π y T hT)
  have h1 := Rem_parts i hp hint hc hg hT N (V := V)
  have h2 := ww_lower i hp hkfin hρ hpoly hS hc hg hΨ hl
  unfold Bd
  have := neg_le_of_abs_le h1
  linarith

lemma Rem_upper (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y)))
    (hρ : 0 < G.ρ i) (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p))
    (hS : Spr G x π y < ⊤) (hc : costAbs G x π y i < ⊤) (hg : gainAbs G x π y i < ⊤)
    {T : ℝ≥0} (hT : 0 < T) (hΨ : ∀ n, pA G x π y n T → 1 ≤ n →
      uu G x π y V i T n + qq G x π y i T n = cc G x π y V i T n) (N : ℕ) :
    Rem G x π y V i T N ≤ Bd c p G x π y i := by
  have hl := Nat.findGreatest_spec (P := fun n => pA G x π y n T) (Nat.zero_le N)
    (pA_zero G x π y T hT)
  have h1 := Rem_parts i hp hint hc hg hT N (V := V)
  have h2 := ww_upper i hp hkfin hρ hpoly hS hc hg hΨ hl
  unfold Bd
  have := le_of_abs_le h1
  linarith

lemma last_good (hp : PathOK G x π y) {T : ℝ≥0} (hT : 0 < T) {l : ℕ} (h : pA G x π y l T)
    (h1 : ¬ pA G x π y (l + 1) T) : aT G x π y l T < bT G x π y l T := by
  have : ((aT G x π y l T : ℝ≥0) : ℝ≥0∞) < (bT G x π y l T : ℝ≥0∞) := by
    rw [aT_coe_of_pA G x π y T h, last_bT hp h h1]
    exact lt_min (time_lt_exitTime hp h.1) h.2
  exact_mod_cast this

lemma Rinf_abs (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y)))
    (hρ : 0 < G.ρ i) (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p))
    (hS : Spr G x π y < ⊤) (hc : costAbs G x π y i < ⊤) (hg : gainAbs G x π y i < ⊤)
    {T : ℝ≥0} (hT : 0 < T) : |Rinf G x π y V i T| ≤ Bd c p G x π y i := by
  obtain ⟨K, hK⟩ := exists_not_pA hp hkfin T
  obtain ⟨hl1, hl2⟩ := lastIdx_spec hT ⟨K, hK⟩
  have hw := (good_bounds i hp hρ hpoly hS hl1 (last_good hp hT hl1 hl2)).1
  have hmin : (((min (exitTime G x π y) (T : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
      exitTime G x π y := by
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  have h1 := abs_integral_le i hint hmin
  obtain ⟨hs, hle, -⟩ := jumps_tsum i hp hc hg
  have hsq : Summable (fun n => qq G x π y i T n) :=
    Summable.of_norm_bounded hs (fun n => by simpa using abs_qq_le i T n)
  have h2 : |∑' n, qq G x π y i T n| ≤
      (costAbs G x π y i).toReal + (gainAbs G x π y i).toReal := by
    have h2a : |∑' n, qq G x π y i T n| ≤ ∑' n, |qq G x π y i T n| := by
      have := norm_tsum_le_tsum_norm hsq.norm
      simpa [Real.norm_eq_abs] using this
    exact le_trans h2a (le_trans (hsq.abs.tsum_le_tsum (abs_qq_le i T) hs) hle)
  have h0 : 0 ≤ (costAbs G x π y i).toReal + (gainAbs G x π y i).toReal := by positivity
  unfold Rinf Bd
  calc _ ≤ |(∫ s in (0 : ℝ)..((min (exitTime G x π y) (T : ℝ≥0∞)).toNNReal : ℝ),
          gfun G x π y i s) + ∑' n, qq G x π y i T n| + |ww G x π y V i T (lastIdx G x π y T)| :=
        abs_add_le _ _
    _ ≤ _ := by linarith [abs_add_le (∫ s in (0 : ℝ)..((min (exitTime G x π y)
          (T : ℝ≥0∞)).toNNReal : ℝ), gfun G x π y i s) (∑' n, qq G x π y i T n)]

end Pathwise

section Limit

variable {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d}
  {V : Player → State d → ℝ} (i : Player) {c : ℝ} {p : ℕ}

lemma tendsto_terminal (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (hρ : 0 < G.ρ i) (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p))
    (hS : Spr G x π y < ⊤) (hfront : ∀ z ∈ frontier G.S, V i z = G.h i z) :
    Tendsto (fun M : ℕ => ww G x π y V i ((M : ℝ≥0) + 1) (lastIdx G x π y ((M : ℝ≥0) + 1)))
      atTop (𝓝 (if exitTime G x π y < ⊤ then
        disc (G.ρ i) (exitTime G x π y) *
          G.h i (ctrl G x π y (exitTime G x π y).toNNReal) else 0)) := by
  have hT : ∀ M : ℕ, (0 : ℝ≥0) < (M : ℝ≥0) + 1 := fun M => by positivity
  by_cases he : exitTime G x π y < ⊤
  · rw [if_pos he]
    have hk : kbar G x π y ≠ ⊤ := fun h => absurd (hkfin h) he.ne
    set K := (kbar G x π y).toNat with hKdef
    obtain ⟨hK1, hK2⟩ := not_alive_succ_kbar G x π y hk
    rw [← hKdef] at hK1 hK2
    have heK := exitTime_of_last hK1 hK2
    have htK := time_lt_exitTime hp hK1
    obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, (exitTime G x π y).toReal ≤ M0 := exists_nat_ge _
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M0, fun M hM => ?_⟩)
    set T : ℝ≥0 := (M : ℝ≥0) + 1 with hTdef
    have heT : exitTime G x π y < (T : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal he.ne, ← ENNReal.ofReal_coe_nnreal]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      rw [hTdef]; push_cast
      have : (M0 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hpK : pA G x π y K T := ⟨hK1, lt_trans htK heT⟩
    have hnK : ¬ pA G x π y (K + 1) T := fun h => hK2 h.1
    have hl : lastIdx G x π y T = K := by
      obtain ⟨h1, h2⟩ := lastIdx_spec (hT M) ⟨K + 1, hnK⟩
      exact last_unique h1 h2 hpK hnK
    have hb : bT G x π y K T = (exitTime G x π y).toNNReal := by
      have := last_bT hp hpK hnK
      rw [min_eq_left heT.le] at this
      rw [← this, ENNReal.toNNReal_coe]
    have hlt := last_good hp (hT M) hpK hnK
    obtain ⟨-, hcl⟩ := endpoint_bound hp hpK hlt hlt.le le_rfl
    rw [hb] at hcl
    have hco : (((exitTime G x π y).toNNReal : ℝ≥0) : ℝ≥0∞) = exitTime G x π y :=
      ENNReal.coe_toNNReal he.ne
    have hle : (stage G x π y K).time ≤ (((exitTime G x π y).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [hco]; exact htK.le
    have hctrl : ctrl G x π y (exitTime G x π y).toNNReal =
        y K (exitTime G x π y).toNNReal := by
      apply ctrl_eq G x π y K _ ((alive_iff G x π y K).1 hK1) hle
      intro h
      exfalso
      have : (K : ℕ∞) = kbar G x π y := by rw [hKdef, ENat.coe_toNat hk]
      rw [this] at h
      exact lt_irrefl _ h
    have hnot : y K (exitTime G x π y).toNNReal ∉ G.S := by
      rw [← path_eq_y G x π y K _ hle]
      have hcont : ContinuousOn (stage G x π y K).path
          {s : ℝ≥0 | (stage G x π y K).time ≤ (s : ℝ≥0∞)} :=
        (hp.cont K hK1).congr (fun s hs => path_eq_y G x π y K s hs)
      have hfin : exitAfter (stage G x π y K).path (stage G x π y K).time G.S < ⊤ := by
        rw [← exitS_succ, ← heK]; exact he
      have := not_mem_exitAfter hp.Sopen hcont hfin
      rwa [← exitS_succ, ← heK] at this
    have hfr : y K (exitTime G x π y).toNNReal ∈ frontier G.S := by
      rw [hp.Sopen.frontier_eq]; exact ⟨hcl, hnot⟩
    simp only
    rw [hl]
    unfold ww
    rw [hb, hfront _ hfr, hctrl]
    unfold disc
    rw [if_neg he.ne, ENNReal.coe_toNNReal_eq_toReal]
  · rw [if_neg he]
    have he' : exitTime G x π y = ⊤ := not_lt_top_iff.1 he
    have hkfin' : kbar G x π y = ⊤ → exitTime G x π y = ⊤ := fun _ => he'
    have hbound : ∀ M : ℕ, |ww G x π y V i ((M : ℝ≥0) + 1) (lastIdx G x π y ((M : ℝ≥0) + 1))|
        ≤ Real.exp (-G.ρ i * ((M : ℝ) + 1)) * Bv c p G x π y := by
      intro M
      set T : ℝ≥0 := (M : ℝ≥0) + 1 with hTdef
      obtain ⟨K, hK⟩ := exists_not_pA hp hkfin T
      obtain ⟨hl1, hl2⟩ := lastIdx_spec (hT M) ⟨K, hK⟩
      have hlt := last_good hp (hT M) hl1 hl2
      have hb : bT G x π y (lastIdx G x π y T) T = T := by
        have := last_bT hp hl1 hl2
        rw [he', min_eq_right le_top] at this
        exact ENNReal.coe_inj.1 this
      obtain ⟨h1, h2⟩ := endpoint_bound hp hl1 hlt hlt.le le_rfl
      have hV := V_bound i hpoly hS h2 h1
      unfold ww
      rw [abs_mul, abs_of_pos (Real.exp_pos _), hb]
      rw [hb] at hV
      have : ((T : ℝ≥0) : ℝ) = (M : ℝ) + 1 := by rw [hTdef]; push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le
    have hlim : Tendsto (fun M : ℕ => Real.exp (-G.ρ i * ((M : ℝ) + 1)) * Bv c p G x π y)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => -G.ρ i * ((M : ℝ) + 1)) atTop atBot := by
        have h2 : Tendsto (fun M : ℕ => G.ρ i * ((M : ℝ) + 1)) atTop atTop :=
          Tendsto.const_mul_atTop hρ
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        exact (tendsto_neg_atTop_atBot.comp h2).congr (fun M => by simp [neg_mul])
      have := (Real.tendsto_exp_atBot.comp h1).mul_const (Bv c p G x π y)
      simpa using this
    exact squeeze_zero_norm (fun M => by rw [Real.norm_eq_abs]; exact hbound M) hlim

lemma tendsto_Rinf (hp : PathOK G x π y) (hkfin : kbar G x π y = ⊤ → exitTime G x π y = ⊤)
    (hint : IntegrableOn (gfun G x π y i) (before (exitTime G x π y)))
    (hρ : 0 < G.ρ i) (hpoly : ∀ z ∈ closure G.S, |V i z| ≤ c * (1 + ‖z‖ ^ p))
    (hS : Spr G x π y < ⊤) (hc : costAbs G x π y i < ⊤) (hg : gainAbs G x π y i < ⊤)
    (hfront : ∀ z ∈ frontier G.S, V i z = G.h i z) :
    Tendsto (fun M : ℕ => Rinf G x π y V i ((M : ℝ≥0) + 1)) atTop
      (𝓝 (pathPayoff G x π y i)) := by
  obtain ⟨hs, -, hsum⟩ := jumps_tsum i hp hc hg
  have h1 := tendsto_running i hint
  have h2 : Tendsto (fun M : ℕ => ∑' n, qq G x π y i ((M : ℝ≥0) + 1) n) atTop
      (𝓝 (∑' n, qinf G x π y i n)) :=
    tendsto_tsum_of_dominated_convergence hs (fun n => tendsto_qq i n)
      (Eventually.of_forall (fun M n => by rw [Real.norm_eq_abs]; exact abs_qq_le i _ n))
  have h3 := tendsto_terminal i hp hkfin hρ hpoly hS hfront
  have := (h1.add h2).add h3
  rw [hsum, ← add_assoc] at this
  unfold gfun at this
  unfold pathPayoff
  refine this.congr (fun M => ?_)
  unfold Rinf gfun
  rfl

end Limit

section Meas

variable {Ω : Type*} [m : MeasurableSpace Ω]

lemma pathOK_of (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))
    {G : Game d k} (hG : G.Standing) {x : State d} (hx : x ∈ G.S) {π : Profile G}
    (hπ : ∀ i, IsStrategy G i (π.C i) (π.ξ i)) {Y : ℕ → ℝ≥0 → Ω → State d}
    (hY : IsRealization P 𝔽 W G x π Y) (ω : Ω) : PathOK G x π (pathOf Y ω) where
  cont n ha := real_cont G x π P 𝔽 W hY ω n ha
  post n ha hf := real_post G x π P 𝔽 W hY ω n ha hf
  mem := post_pre_mem G x π (pathOf Y ω) (fun n ha hf => real_post G x π P 𝔽 W hY ω n ha hf)
    hG hx (fun j => (hπ j).2.2.1)
  lim := hY.2 ω
  Sopen := hG.2.1
  Copen j := (hπ j).1

lemma meas_ind {A : Set Ω} (hA : MeasurableSet A) {a a' : Ω → ℝ} (ha' : Measurable a')
    (hEa : ∀ ω ∈ A, a' ω = a ω) {Z Z' : Ω → State d} (hZ' : Measurable Z')
    (hEZ : ∀ ω ∈ A, Z' ω = Z ω) {F : State d → ℝ} {C : Set (State d)}
    (hF : Measurable (C.piecewise F 0)) (hZC : ∀ ω ∈ A, Z ω ∈ C) (ρ : ℝ) :
    Measurable (A.indicator fun ω => Real.exp (-ρ * a ω) * F (Z ω)) := by
  have heq : A.indicator (fun ω => Real.exp (-ρ * a ω) * F (Z ω)) =
      A.indicator (fun ω => Real.exp (-ρ * a' ω) * (C.piecewise F 0) (Z' ω)) := by
    apply Set.indicator_congr
    intro ω hω
    simp only
    rw [hEa ω hω, hEZ ω hω, Set.piecewise_eq_of_mem _ _ _ (hZC ω hω)]
  rw [heq]
  refine Measurable.indicator ?_ hA
  exact (Real.measurable_exp.comp (measurable_const.mul ha')).mul (hF.comp hZ')

lemma measurable_piecewise_of_contOn {F : State d → ℝ} {C : Set (State d)}
    (hC : MeasurableSet C) (hF : ContinuousOn F C) : Measurable (C.piecewise F 0) :=
  hF.measurable_piecewise continuousOn_const hC

lemma measurableSet_imp (Pr : Prop) {s : Set Ω} (hs : MeasurableSet s) :
    MeasurableSet {ω | Pr → ω ∈ s} := by
  by_cases h : Pr
  · simp only [h, true_imp_iff]; exact hs
  · simp only [h, false_imp_iff, Set.setOf_true, MeasurableSet.univ]

lemma measurableSet_fG (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (N n : ℕ) :
    MeasurableSet {ω | Nat.findGreatest (fun j => ω ∈ A j) N = n} := by
  have : {ω | Nat.findGreatest (fun j => ω ∈ A j) N = n} =
      {ω | n ≤ N} ∩ {ω | n ≠ 0 → ω ∈ A n} ∩
        ⋂ j : ℕ, {ω | n < j → j ≤ N → ω ∈ (A j)ᶜ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Nat.findGreatest_eq_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun j hj1 hj2 => h3 hj1 hj2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun j hj1 hj2 => h3 hj1 hj2⟩
  rw [this]
  refine ((MeasurableSet.const _).inter (measurableSet_imp _ (hA n))).inter
    (MeasurableSet.iInter fun j => ?_)
  have h1 := measurableSet_imp (j ≤ N) (hA j).compl
  exact measurableSet_imp (n < j) h1

end Meas

section MeasRem

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m)
  (W : ℝ≥0 → Ω → (Fin k → ℝ))

lemma ww_mem_closure {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d}
    (hp : PathOK G x π y) {T : ℝ≥0} {n : ℕ} (h : pA G x π y n T) :
    y n (bT G x π y n T) ∈ closure G.S := by
  rcases lt_or_eq_of_le (aT_le_bT G x π y T h) with hlt | heq
  · exact (endpoint_bound hp h hlt hlt.le le_rfl).2
  · rw [← heq, aT_of_pA G x π y T h, hp.post n h.1 (lt_of_lt_of_le h.2 le_top)]
    exact subset_closure (hp.mem n h.1).1

lemma uu_mem {G : Game d k} {x : State d} {π : Profile G} {y : ℕ → ℝ≥0 → State d}
    (hp : PathOK G x π y) {T : ℝ≥0} {n : ℕ} (h : pA G x π y n T) :
    y n (aT G x π y n T) ∈ closure G.S := by
  rw [aT_of_pA G x π y T h, hp.post n h.1 (lt_of_lt_of_le h.2 le_top)]
  exact subset_closure (hp.mem n h.1).1

variable {P 𝔽 W}
variable (hW : IsBrownianBasis P 𝔽 W) {G : Game d k} (hG : G.Standing) {x : State d}
  (hx : x ∈ G.S) {π : Profile G} (hπ : ∀ i, IsStrategy G i (π.C i) (π.ξ i))
  {Y : ℕ → ℝ≥0 → Ω → State d} (hY : IsRealization P 𝔽 W G x π Y)
  {V : Player → State d → ℝ} (i : Player) (hVc : ContinuousOn (V i) (closure G.S))

include hW hG hx hπ hY hVc in
lemma meas_uu (T : ℝ≥0) (n : ℕ) :
    Measurable (fun ω => if pA G x π (pathOf Y ω) n T then
      uu G x π (pathOf Y ω) V i T n else 0) := by
  obtain ⟨hA, ha, -, hZa, -⟩ := GameP.endpoints_ind P 𝔽 W hW G hG x hx π hπ Y hY n T
  have heq : (fun ω => if pA G x π (pathOf Y ω) n T then uu G x π (pathOf Y ω) V i T n else 0)
      = {ω | pA G x π (pathOf Y ω) n T}.indicator (fun ω =>
        Real.exp (-G.ρ i * (aT G x π (pathOf Y ω) n T : ℝ)) *
          V i (Y n (aT G x π (pathOf Y ω) n T) ω)) := by
    funext ω
    by_cases h : pA G x π (pathOf Y ω) n T
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h)]
      rfl
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h)]
  rw [heq]
  exact meas_ind hA ha (fun ω hω => Set.indicator_of_mem hω _) hZa
    (fun ω hω => Set.indicator_of_mem hω _)
    (measurable_piecewise_of_contOn isClosed_closure.measurableSet hVc)
    (fun ω hω => uu_mem (pathOK_of P 𝔽 W hG hx hπ hY ω) hω) _

include hW hG hx hπ hY hVc in
lemma meas_ww_on {A : Set Ω} (hAm : MeasurableSet A) (T : ℝ≥0) (n : ℕ)
    (hA : ∀ ω ∈ A, pA G x π (pathOf Y ω) n T) :
    Measurable (A.indicator (fun ω => ww G x π (pathOf Y ω) V i T n)) := by
  obtain ⟨-, -, hb, -, hZb⟩ := GameP.endpoints_ind P 𝔽 W hW G hG x hx π hπ Y hY n T
  exact meas_ind (a := fun ω => (bT G x π (pathOf Y ω) n T : ℝ))
    (Z := fun ω => Y n (bT G x π (pathOf Y ω) n T) ω) hAm hb
    (fun ω hω => Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from hA ω hω) _)
    hZb (fun ω hω => Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from hA ω hω) _)
    (measurable_piecewise_of_contOn isClosed_closure.measurableSet hVc)
    (fun ω hω => ww_mem_closure (pathOK_of P 𝔽 W hG hx hπ hY ω) (hA ω hω)) _

include hW hG hx hπ hY hVc in
lemma meas_ww (T : ℝ≥0) (n : ℕ) :
    Measurable (fun ω => if pA G x π (pathOf Y ω) n T then
      ww G x π (pathOf Y ω) V i T n else 0) := by
  obtain ⟨hA, -⟩ := GameP.endpoints_ind P 𝔽 W hW G hG x hx π hπ Y hY n T
  have heq : (fun ω => if pA G x π (pathOf Y ω) n T then ww G x π (pathOf Y ω) V i T n else 0)
      = {ω | pA G x π (pathOf Y ω) n T}.indicator (fun ω => ww G x π (pathOf Y ω) V i T n) := by
    funext ω
    by_cases h : pA G x π (pathOf Y ω) n T
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω | pA G x π (pathOf Y ω) n T} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω | pA G x π (pathOf Y ω) n T} from h)]
  rw [heq]
  exact meas_ww_on hW hG hx hπ hY i hVc hA T n (fun ω hω => hω)

include hW hG hx hπ hY hVc in
lemma meas_fGterm {T : ℝ≥0} (hT : 0 < T) (N : ℕ) :
    Measurable (fun ω => ww G x π (pathOf Y ω) V i T
      (Nat.findGreatest (fun n => pA G x π (pathOf Y ω) n T) N)) := by
  have hA : ∀ n, MeasurableSet {ω | pA G x π (pathOf Y ω) n T} := fun n =>
    (GameP.endpoints_ind P 𝔽 W hW G hG x hx π hπ Y hY n T).1
  have heq : (fun ω => ww G x π (pathOf Y ω) V i T
      (Nat.findGreatest (fun n => pA G x π (pathOf Y ω) n T) N)) =
      fun ω => ∑ n ∈ Finset.range (N + 1),
        {ω | Nat.findGreatest (fun j => ω ∈ {ω | pA G x π (pathOf Y ω) j T}) N = n}.indicator
          (fun ω => ww G x π (pathOf Y ω) V i T n) ω := by
    funext ω
    rw [Finset.sum_eq_single (Nat.findGreatest (fun n => pA G x π (pathOf Y ω) n T) N)]
    · rw [Set.indicator_of_mem]; rfl
    · intro b _ hb
      rw [Set.indicator_of_notMem]
      exact fun h => hb h.symm
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.findGreatest_le N))) h
  rw [heq]
  refine Finset.measurable_fun_sum _ (fun n _ => ?_)
  refine meas_ww_on hW hG hx hπ hY i hVc (measurableSet_fG _ hA N n) T n ?_
  intro ω hω
  have hω' : Nat.findGreatest (fun j => pA G x π (pathOf Y ω) j T) N = n := hω
  rw [← hω']
  exact Nat.findGreatest_spec (P := fun j => pA G x π (pathOf Y ω) j T) (Nat.zero_le N)
    (pA_zero G x π _ T hT)

lemma measurableSet_mover (hstage : ∀ n, MeasurableSet {ω | alive G x π (pathOf Y ω) n} ∧
      MeasurableSet {ω | alive G x π (pathOf Y ω) n ∧
        (stage G x π (pathOf Y ω) n).mover = Player.one}) (n : ℕ) (j : Player) :
    MeasurableSet {ω | alive G x π (pathOf Y ω) n ∧ (stage G x π (pathOf Y ω) n).mover = j} := by
  cases j
  · exact (hstage n).2
  · have : {ω | alive G x π (pathOf Y ω) n ∧ (stage G x π (pathOf Y ω) n).mover = Player.two} =
        {ω | alive G x π (pathOf Y ω) n} \ {ω | alive G x π (pathOf Y ω) n ∧
          (stage G x π (pathOf Y ω) n).mover = Player.one} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_diff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => by rw [h2] at h; exact absurd h.2 (by decide)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        cases hm : (stage G x π (pathOf Y ω) n).mover
        · exact absurd ⟨h1, hm⟩ h2
        · rfl
    rw [this]
    exact (hstage n).1.diff (hstage n).2

include hW hG hx hπ hY in
lemma meas_qq (T : ℝ≥0) (n : ℕ) : Measurable (fun ω => qq G x π (pathOf Y ω) i T n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun ω => qq G x π (pathOf Y ω) i T 0) = fun _ => 0 := by
      funext ω; unfold qq; rw [if_neg (fun h => by omega)]
    rw [this]; exact measurable_const
  have hsm := fun n => stage_measurable P 𝔽 W hW G hG x hx π hπ Y hY n
  obtain ⟨hA, ha, -⟩ := GameP.endpoints_ind P 𝔽 W hW G hG x hx π hπ Y hY n T
  have hB := measurableSet_mover (fun n => ⟨(hsm n).1, (hsm n).2.2.1⟩) n i
  set A := {ω | pA G x π (pathOf Y ω) n T}
  set B := {ω | alive G x π (pathOf Y ω) n ∧ (stage G x π (pathOf Y ω) n).mover = i}
  have heq : (fun ω => qq G x π (pathOf Y ω) i T n) =
      (A ∩ B).indicator (fun ω => Real.exp (-G.ρ i * (aT G x π (pathOf Y ω) n T : ℝ)) *
        (fun z => G.cost i z (π.ξ i z)) (stage G x π (pathOf Y ω) n).pre) +
      (A ∩ Bᶜ).indicator (fun ω => Real.exp (-G.ρ i * (aT G x π (pathOf Y ω) n T : ℝ)) *
        (fun z => G.gain i z (π.ξ i.other z)) (stage G x π (pathOf Y ω) n).pre) := by
    funext ω
    simp only [Pi.add_apply]
    unfold qq jumpPay
    by_cases h : pA G x π (pathOf Y ω) n T
    · rw [if_pos ⟨h, hn⟩]
      by_cases hm : (stage G x π (pathOf Y ω) n).mover = i
      · rw [if_pos hm, Set.indicator_of_mem (show ω ∈ A ∩ B from ⟨h, h.1, hm⟩),
          Set.indicator_of_notMem (show ω ∉ A ∩ Bᶜ from fun h' => h'.2 ⟨h.1, hm⟩), add_zero]
      · rw [if_neg hm, Set.indicator_of_notMem (show ω ∉ A ∩ B from fun h' => hm h'.2.2),
          Set.indicator_of_mem (show ω ∈ A ∩ Bᶜ from ⟨h, fun h' => hm h'.2⟩), zero_add]
    · rw [if_neg (fun h' => h h'.1), Set.indicator_of_notMem (show ω ∉ A ∩ B from fun h' => h h'.1),
        Set.indicator_of_notMem (show ω ∉ A ∩ Bᶜ from fun h' => h h'.1), add_zero]
  rw [heq]
  have hcost : ContinuousOn (fun z => G.cost i z (π.ξ i z)) G.S := by
    have h1 := hG.2.2.2.2.2.2.2.2.1 i
    exact h1.comp (continuousOn_id.prodMk (hπ i).2.2.2)
      (fun z hz => ⟨hz, (hπ i).2.2.1 z hz⟩)
  have hgain : ContinuousOn (fun z => G.gain i z (π.ξ i.other z)) G.S := by
    have h1 := hG.2.2.2.2.2.2.2.2.2 i
    exact h1.comp (continuousOn_id.prodMk (hπ i.other).2.2.2)
      (fun z hz => ⟨hz, (hπ i.other).2.2.1 z hz⟩)
  have hpre : ∀ ω ∈ A, (stage G x π (pathOf Y ω) n).pre ∈ G.S := fun ω hω =>
    ((pathOK_of P 𝔽 W hG hx hπ hY ω).mem n hω.1).2 hn
  have hEZ : ∀ ω ∈ A, {ω | alive G x π (pathOf Y ω) n}.indicator
      (fun ω => (stage G x π (pathOf Y ω) n).pre) ω = (stage G x π (pathOf Y ω) n).pre :=
    fun ω hω => Set.indicator_of_mem (show ω ∈ {ω | alive G x π (pathOf Y ω) n} from hω.1) _
  refine Measurable.add ?_ ?_
  · exact meas_ind (hA.inter hB) ha (fun ω hω => Set.indicator_of_mem hω.1 _) (hsm n).2.2.2.1
      (fun ω hω => hEZ ω hω.1) (measurable_piecewise_of_contOn hG.2.1.measurableSet hcost)
      (fun ω hω => hpre ω hω.1) _
  · exact meas_ind (hA.inter hB.compl) ha (fun ω hω => Set.indicator_of_mem hω.1 _)
      (hsm n).2.2.2.1 (fun ω hω => hEZ ω hω.1)
      (measurable_piecewise_of_contOn hG.2.1.measurableSet hgain)
      (fun ω hω => hpre ω hω.1) _

include hW hG hx hπ hY hVc in
lemma aesm_Rem {T : ℝ≥0} (hpv : ∀ n, AEStronglyMeasurable
      (fun ω => pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T) P)
    (hT : 0 < T) (N : ℕ) :
    AEStronglyMeasurable (fun ω => Rem G x π (pathOf Y ω) V i T N) P := by
  have heq : (fun ω => Rem G x π (pathOf Y ω) V i T N) = fun ω =>
      (∑ n ∈ Finset.range (N + 1),
        ((if pA G x π (pathOf Y ω) n T then uu G x π (pathOf Y ω) V i T n else 0)
          - (if pA G x π (pathOf Y ω) n T then ww G x π (pathOf Y ω) V i T n else 0)
          - pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T))
      + (∑ n ∈ Finset.range (N + 1), qq G x π (pathOf Y ω) i T n)
      + ww G x π (pathOf Y ω) V i T
          (Nat.findGreatest (fun n => pA G x π (pathOf Y ω) n T) N) := by
    funext ω
    unfold Rem
    congr 2
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold pieceVal
    split_ifs <;> (try simp only [uu, ww, II]) <;> ring
  rw [heq]
  refine (AEStronglyMeasurable.add ?_ ?_).add
    (meas_fGterm hW hG hx hπ hY i hVc hT N).aestronglyMeasurable
  · exact Finset.aestronglyMeasurable_fun_sum _ (fun n _ =>
      (((meas_uu hW hG hx hπ hY i hVc T n).aestronglyMeasurable).sub
        (meas_ww hW hG hx hπ hY i hVc T n).aestronglyMeasurable).sub (hpv n))
  · exact Finset.aestronglyMeasurable_fun_sum _ (fun n _ =>
      (meas_qq hW hG hx hπ hY i T n).aestronglyMeasurable)

include hW hG hx hπ hY in
lemma meas_Spr : Measurable (fun ω => Spr G x π (pathOf Y ω)) := by
  unfold Spr
  refine Measurable.iSup fun n => Measurable.iSup fun q => ?_
  set q' : ℝ≥0 := (q : ℝ).toNNReal with hq'
  set T' : ℝ≥0 := q' + 1 with hT'
  obtain ⟨hA, ha, hb, -⟩ := GameP.endpoints_ind P 𝔽 W hW G hG x hx π hπ Y hY n T'
  set A := {ω | pA G x π (pathOf Y ω) n T'}
  set E := A ∩ {ω | A.indicator (fun ω => (aT G x π (pathOf Y ω) n T' : ℝ)) ω < (q' : ℝ)} ∩
    {ω | (q' : ℝ) < A.indicator (fun ω => (bT G x π (pathOf Y ω) n T' : ℝ)) ω} with hE
  have hEm : MeasurableSet E :=
    (hA.inter (measurableSet_lt ha measurable_const)).inter (measurableSet_lt measurable_const hb)
  have hZ := ((hY.1 n).2.1 q').mono (𝔽.le q') le_rfl
  have hiff : ∀ ω, (alive G x π (pathOf Y ω) n ∧ (stage G x π (pathOf Y ω) n).time < (q' : ℝ≥0∞) ∧
      (q' : ℝ≥0∞) < min (stage G x π (pathOf Y ω) (n + 1)).time
        (stage G x π (pathOf Y ω) (n + 1)).exitS) ↔ ω ∈ E := by
    intro ω
    have hqT : (q' : ℝ≥0∞) < (T' : ℝ≥0∞) := by
      rw [hT']; exact_mod_cast (lt_add_one q')
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hp : pA G x π (pathOf Y ω) n T' := ⟨h1, lt_trans h2 hqT⟩
      refine ⟨⟨hp, ?_⟩, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        rw [Set.indicator_of_mem (show ω ∈ A from hp)]
        have : ((aT G x π (pathOf Y ω) n T' : ℝ≥0) : ℝ≥0∞) < q' := by
          rw [aT_coe_of_pA G x π _ T' hp]; exact h2
        exact_mod_cast this
      · simp only [Set.mem_ofPred_eq]
        rw [Set.indicator_of_mem (show ω ∈ A from hp)]
        have : (q' : ℝ≥0∞) < (bT G x π (pathOf Y ω) n T' : ℝ≥0∞) := by
          rw [bT_coe]; exact lt_min h3 hqT
        exact_mod_cast this
    · rintro ⟨⟨hp, h2⟩, h3⟩
      simp only [Set.mem_ofPred_eq] at h2 h3
      rw [Set.indicator_of_mem (show ω ∈ A from hp)] at h2 h3
      have h2' : ((aT G x π (pathOf Y ω) n T' : ℝ≥0) : ℝ≥0∞) < q' := by exact_mod_cast h2
      have h3' : (q' : ℝ≥0∞) < (bT G x π (pathOf Y ω) n T' : ℝ≥0∞) := by exact_mod_cast h3
      rw [aT_coe_of_pA G x π _ T' hp] at h2'
      rw [bT_coe] at h3'
      exact ⟨hp.1, h2', lt_of_lt_of_le h3' (min_le_left _ _)⟩
  have heq : (fun ω => sampleF G x π (pathOf Y ω) n q) = E.indicator (fun ω =>
      ((‖(if (if alive G x π (pathOf Y ω) n then (stage G x π (pathOf Y ω) n).time else ⊤)
          ≤ (q' : ℝ≥0∞) then Y n q' ω else 0)‖₊ : ℝ≥0) : ℝ≥0∞)) := by
    funext ω
    unfold sampleF
    by_cases h : alive G x π (pathOf Y ω) n ∧ (stage G x π (pathOf Y ω) n).time < (q' : ℝ≥0∞) ∧
      (q' : ℝ≥0∞) < min (stage G x π (pathOf Y ω) (n + 1)).time
        (stage G x π (pathOf Y ω) (n + 1)).exitS
    · rw [if_pos h, Set.indicator_of_mem ((hiff ω).1 h), if_pos h.1, if_pos h.2.1.le]
      rfl
    · rw [if_neg h, Set.indicator_of_notMem (fun h' => h ((hiff ω).2 h'))]
  rw [heq]
  exact (hZ.nnnorm.coe_nnreal_ennreal).indicator hEm

end MeasRem

section Assembly

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

lemma fatou_le {f : ℕ → Ω → ℝ} {g B : Ω → ℝ} {C : ℝ} (hf : ∀ N, Integrable (f N) P)
    (hB : Integrable B P) (hlow : ∀ N, ∀ᵐ ω ∂P, -B ω ≤ f N ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun N => f N ω) atTop (𝓝 (g ω))) (hg : Integrable g P)
    (hC : ∀ N, ∫ ω, f N ω ∂P ≤ C) : ∫ ω, g ω ∂P ≤ C := by
  have hlow' : ∀ᵐ ω ∂P, ∀ N, -B ω ≤ f N ω := ae_all_iff.2 hlow
  have hgB : 0 ≤ᵐ[P] fun ω => g ω + B ω := by
    filter_upwards [hlow', hlim] with ω h1 h2
    have : -B ω ≤ g ω := ge_of_tendsto' h2 h1
    simp only [Pi.zero_apply]; linarith
  have hfB : ∀ N, 0 ≤ᵐ[P] fun ω => f N ω + B ω := fun N => by
    filter_upwards [hlow N] with ω h
    simp only [Pi.zero_apply]; linarith
  have hC0 : 0 ≤ C + ∫ ω, B ω ∂P := by
    have h1 := integral_nonneg_of_ae (hfB 0)
    rw [integral_add (hf 0) hB] at h1
    linarith [hC 0]
  have key : ENNReal.ofReal (∫ ω, (g ω + B ω) ∂P) ≤ ENNReal.ofReal (C + ∫ ω, B ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun ω => g ω + B ω) (hg.add hB) hgB]
    calc ∫⁻ ω, ENNReal.ofReal (g ω + B ω) ∂P
        = ∫⁻ ω, liminf (fun N => ENNReal.ofReal (f N ω + B ω)) atTop ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hlim] with ω h
          symm
          apply Tendsto.liminf_eq
          exact (ENNReal.continuous_ofReal.tendsto _).comp (h.add_const (B ω))
      _ ≤ liminf (fun N => ∫⁻ ω, ENNReal.ofReal (f N ω + B ω) ∂P) atTop :=
          lintegral_liminf_le' (fun N => ((hf N).add hB).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal (C + ∫ ω, B ω ∂P) := by
          apply liminf_le_of_frequently_le'
          refine Frequently.of_forall (fun N => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω => f N ω + B ω) ((hf N).add hB) (hfB N)]
          apply ENNReal.ofReal_le_ofReal
          rw [integral_add (hf N) hB]
          linarith [hC N]
  have h2 := (ENNReal.ofReal_le_ofReal_iff hC0).1 key
  rw [integral_add hg hB] at h2
  linarith

variable {𝔽 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → (Fin k → ℝ)}
  {G : Game d k} {x : State d} {π : Profile G} {Y : ℕ → ℝ≥0 → Ω → State d}
  {V : Player → State d → ℝ} {i : Player} {c : ℝ} {p : ℕ}
  {δ : (i : Player) → State d → G.Imp i}

def Good (G : Game d k) (x : State d) (π : Profile G) (y : ℕ → ℝ≥0 → State d) (i : Player) :
    Prop :=
  PathOK G x π y ∧ (kbar G x π y = ⊤ → exitTime G x π y = ⊤) ∧
    IntegrableOn (gfun G x π y i) (before (exitTime G x π y)) ∧
    Spr G x π y < ⊤ ∧ costAbs G x π y i < ⊤ ∧ gainAbs G x π y i < ⊤

lemma ae_good (hW : IsBrownianBasis P 𝔽 W) (hG : G.Standing) (hx : x ∈ G.S)
    (hY : IsAdmissible P 𝔽 W G x π Y) :
    ∀ᵐ ω ∂P, Good G x π (pathOf Y ω) i := by
  obtain ⟨hπ, hreal, hL1, hsup, -, hkfin, -⟩ := hY
  have hp := pathOK_of P 𝔽 W hG hx hπ hreal
  have hSm := meas_Spr hW hG hx hπ hreal
  have hrun := ae_lt_top' (hL1 i).1.1 (hL1 i).1.2.ne
  have hcost := ae_lt_top' (hL1 i).2.2.1.1 (hL1 i).2.2.1.2.ne
  have hgain := ae_lt_top' (hL1 i).2.2.2.1 (hL1 i).2.2.2.2.ne
  have hS : ∀ᵐ ω ∂P, Spr G x π (pathOf Y ω) < ⊤ := by
    refine ae_lt_top hSm (ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ω => ?_) (hsup 1)))
    rw [pow_one]; exact Spr_le_supNorm (hp ω)
  filter_upwards [hrun, hcost, hgain, hS, hkfin] with ω h1 h2 h3 h4 h5
  exact ⟨hp ω, h5, integrableOn_g i (hp ω) (hG.2.2.2.2.2.2.1 i) h1, h4, h2, h3⟩

lemma integrable_Bd (hW : IsBrownianBasis P 𝔽 W) (hG : G.Standing) (hx : x ∈ G.S)
    (hY : IsAdmissible P 𝔽 W G x π Y) (c : ℝ) (p : ℕ) :
    Integrable (fun ω => Bd c p G x π (pathOf Y ω) i) P := by
  have := hW.1
  obtain ⟨hπ, hreal, hL1, hsup, -⟩ := hY
  have hp := pathOK_of P 𝔽 W hG hx hπ hreal
  have hSm := meas_Spr hW hG hx hπ hreal
  have h1 := integrable_toReal_of_lintegral_ne_top (hL1 i).1.1 (hL1 i).1.2.ne
  have h2 := integrable_toReal_of_lintegral_ne_top (hL1 i).2.2.1.1 (hL1 i).2.2.1.2.ne
  have h3 := integrable_toReal_of_lintegral_ne_top (hL1 i).2.2.2.1 (hL1 i).2.2.2.2.ne
  have h4 := integrable_toReal_of_lintegral_ne_top (hSm.pow_const p).aemeasurable
    (ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ω =>
      pow_le_pow_left' (Spr_le_supNorm (hp ω)) p) (hsup p)))
  unfold Bd Bv
  simp only [← ENNReal.toReal_pow] 
  exact (h1.add ((h2.add h3).const_mul 2)).add ((integrable_const 1).add h4 |>.const_mul _)

lemma Ri_facts (hW : IsBrownianBasis P 𝔽 W) (hG : G.Standing) (hx : x ∈ G.S)
    (hV : VerificationHypotheses G V δ) (hY : IsAdmissible P 𝔽 W G x π Y)
    {T : ℝ≥0} (hT : 0 < T)
    (hpv : ∀ n, AEStronglyMeasurable
      (fun ω => pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T) P) :
    (∀ N, AEStronglyMeasurable (fun ω => Rem G x π (pathOf Y ω) V i T N) P) ∧
    (∀ᵐ ω ∂P, Tendsto (fun N => Rem G x π (pathOf Y ω) V i T N) atTop
      (𝓝 (Rinf G x π (pathOf Y ω) V i T))) ∧
    Integrable (fun ω => Rinf G x π (pathOf Y ω) V i T) P := by
  have hVc := (hV i).2.2.2.1.2.2.1
  obtain ⟨c, p, hpoly⟩ := (hV i).2.2.2.1.2.2.2
  have hρ := hG.2.2.2.2.2.1 i
  have hR := fun N => aesm_Rem hW hG hx hY.1 hY.2.1 i hVc hpv hT N
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => Rem G x π (pathOf Y ω) V i T N) atTop
      (𝓝 (Rinf G x π (pathOf Y ω) V i T)) := by
    filter_upwards [ae_good (i := i) hW hG hx hY] with ω hg
    obtain ⟨K, hK⟩ := Rem_eq_Rinf i hg.1 hg.2.1 hg.2.2.1 (V := V) hT
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun N hN => (hK N hN).symm⟩)
  refine ⟨hR, hlim, ?_⟩
  refine Integrable.mono' (integrable_Bd (i := i) hW hG hx hY c p)
    (aestronglyMeasurable_of_tendsto_ae atTop hR hlim) ?_
  filter_upwards [ae_good (i := i) hW hG hx hY] with ω hg
  rw [Real.norm_eq_abs]
  exact Rinf_abs i hg.1 hg.2.1 hg.2.2.1 hρ hpoly hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2 hT

lemma tendsto_int_Ri (hW : IsBrownianBasis P 𝔽 W) (hG : G.Standing) (hx : x ∈ G.S)
    (hV : VerificationHypotheses G V δ) (hY : IsAdmissible P 𝔽 W G x π Y)
    (hpv : ∀ M n, AEStronglyMeasurable
      (fun ω => pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1)) P) :
    Tendsto (fun M : ℕ => ∫ ω, Rinf G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) ∂P) atTop
      (𝓝 (payoff P G x π Y i)) := by
  obtain ⟨c, p, hpoly⟩ := (hV i).2.2.2.1.2.2.2
  have hρ := hG.2.2.2.2.2.1 i
  have hT : ∀ M : ℕ, (0 : ℝ≥0) < (M : ℝ≥0) + 1 := fun M => by positivity
  unfold payoff
  refine tendsto_integral_of_dominated_convergence (fun ω => Bd c p G x π (pathOf Y ω) i)
    (fun M => (Ri_facts hW hG hx hV hY (hT M) (hpv M)).2.2.aestronglyMeasurable)
    (integrable_Bd hW hG hx hY c p) (fun M => ?_) ?_
  · filter_upwards [ae_good (i := i) hW hG hx hY] with ω hg
    rw [Real.norm_eq_abs]
    exact Rinf_abs i hg.1 hg.2.1 hg.2.2.1 hρ hpoly hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2 (hT M)
  · filter_upwards [ae_good (i := i) hW hG hx hY] with ω hg
    exact tendsto_Rinf i hg.1 hg.2.1 hg.2.2.1 hρ hpoly hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2
      (hV i).2.2.1.1

end Assembly

end Book

variable {d k : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
variable (P : Measure Ω) (𝔽 : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → (Fin k → ℝ))

open Classical in

theorem step_generic_le (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (x : State d) (hx : x ∈ G.S) (i : Player)
    (π : Profile G) (hC : π.C i.other = contRegion G V δ i.other)
    (hξ : π.ξ i.other = δ i.other)
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsAdmissible P 𝔽 W G x π Y) :
    payoff P G x π Y i ≤ V i x := by
  have hPr := hW.1
  obtain ⟨c, p, hpoly⟩ := (hV i).2.2.2.1.2.2.2
  have hρ := hG.2.2.2.2.2.1 i
  have hπ := hY.1
  have hp := Book.pathOK_of P 𝔽 W hG hx hπ hY.2.1
  have hT : ∀ M : ℕ, (0 : ℝ≥0) < (M : ℝ≥0) + 1 := fun M => by positivity
  have hpvI : ∀ (T : ℝ≥0) n, Integrable
      (fun ω => pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T) P :=
    fun T n => (piece_game_le P 𝔽 W hW G hG V δ hV x hx i π hC Y hY n T).1
  have hpv0 : ∀ (T : ℝ≥0) n,
      0 ≤ ∫ ω, pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T ∂P :=
    fun T n => (piece_game_le P 𝔽 W hW G hG V δ hV x hx i π hC Y hY n T).2
  have hΨ : ∀ ω (T : ℝ≥0) n, pA G x π (pathOf Y ω) n T → 1 ≤ n →
      Book.uu G x π (pathOf Y ω) V i T n + Book.qq G x π (pathOf Y ω) i T n ≤
        Book.cc G x π (pathOf Y ω) V i T n :=
    fun ω T n h hn => Book.psi_le x (pathOf Y ω) i T hV hC hξ (hπ i).2.2.1 (hp ω).cont
      (hp ω).post (fun n ha => ((hp ω).mem n ha).2) (hp ω).Copen h hn
  have hBd := Book.integrable_Bd (i := i) hW hG hx hY c p
  have hgood := Book.ae_good (i := i) hW hG hx hY
  have hRi : ∀ M : ℕ, ∫ ω, Book.Rinf G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) ∂P ≤ V i x := by
    intro M
    obtain ⟨hR, hlim, hint⟩ := Book.Ri_facts hW hG hx hV hY (hT M)
      (fun n => (hpvI _ n).aestronglyMeasurable)
    have hup : ∀ N ω, Book.Rem G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) N ≤ V i x -
        ∑ n ∈ Finset.range (N + 1),
          pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1) := by
      intro N ω
      have hid := Book.identity i (hp ω).post (hT M) N (V := V)
      have hnn : 0 ≤ ∑ n ∈ Finset.range (N + 1),
          (if pA G x π (pathOf Y ω) n ((M : ℝ≥0) + 1) ∧ 1 ≤ n then
            Book.cc G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) n -
              Book.uu G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) n -
              Book.qq G x π (pathOf Y ω) i ((M : ℝ≥0) + 1) n else 0) := by
        refine Finset.sum_nonneg (fun n _ => ?_)
        split_ifs with h
        · linarith [hΨ ω _ n h.1 h.2]
        · exact le_rfl
      linarith
    have hlow : ∀ N, ∀ᵐ ω ∂P, -Book.Bd c p G x π (pathOf Y ω) i ≤
        Book.Rem G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) N := fun N => by
      filter_upwards [hgood] with ω hg
      exact Book.Rem_lower i hg.1 hg.2.1 hg.2.2.1 hρ hpoly hg.2.2.2.1 hg.2.2.2.2.1
        hg.2.2.2.2.2 (hT M) (hΨ ω _) N
    have hsumI : ∀ N, Integrable (fun ω => ∑ n ∈ Finset.range (N + 1),
        pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1)) P :=
      fun N => integrable_finset_sum _ (fun n _ => hpvI _ n)
    have hRint : ∀ N, Integrable
        (fun ω => Book.Rem G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) N) P := by
      intro N
      refine Integrable.mono' (g := fun ω => |V i x - ∑ n ∈ Finset.range (N + 1),
            pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1)| +
          |Book.Bd c p G x π (pathOf Y ω) i|)
        (((integrable_const (V i x)).sub (hsumI N)).abs.add hBd.abs) (hR N) ?_
      filter_upwards [hlow N] with ω hl
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hup N ω
      constructor
      · linarith [le_abs_self (Book.Bd c p G x π (pathOf Y ω) i), abs_nonneg (V i x -
          ∑ n ∈ Finset.range (N + 1),
            pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1))]
      · linarith [le_abs_self (V i x - ∑ n ∈ Finset.range (N + 1),
            pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1)),
          abs_nonneg (Book.Bd c p G x π (pathOf Y ω) i)]
    have hRle : ∀ N, ∫ ω, Book.Rem G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) N ∂P ≤ V i x := by
      intro N
      calc _ ≤ ∫ ω, (V i x - ∑ n ∈ Finset.range (N + 1),
            pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1)) ∂P :=
            integral_mono (hRint N) ((integrable_const _).sub (hsumI N)) (hup N)
        _ = V i x - ∑ n ∈ Finset.range (N + 1), ∫ ω,
            pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1) ∂P := by
            rw [integral_sub (integrable_const _) (hsumI N), integral_const,
              integral_finset_sum _ (fun n _ => hpvI _ n)]
            simp
        _ ≤ V i x := by
            have := Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (N + 1)) => hpv0 ((M : ℝ≥0) + 1) n)
            linarith
    exact Book.fatou_le hRint hBd hlow hlim hint hRle
  have := Book.tendsto_int_Ri hW hG hx hV hY (fun M n => (hpvI _ n).aestronglyMeasurable)
  exact le_of_tendsto' this hRi

open Classical in

theorem step_generic_eq (hW : IsBrownianBasis P 𝔽 W) (G : Game d k) (hG : G.Standing)
    (V : Player → State d → ℝ) (δ : (i : Player) → State d → G.Imp i)
    (hV : VerificationHypotheses G V δ) (x : State d) (hx : x ∈ G.S) (i : Player)
    (Y : ℕ → ℝ≥0 → Ω → State d) (hY : IsAdmissible P 𝔽 W G x (starProfile G V δ) Y) :
    V i x = payoff P G x (starProfile G V δ) Y i := by
  have hPr := hW.1
  set π := starProfile G V δ with hπdef
  obtain ⟨c, p, hpoly⟩ := (hV i).2.2.2.1.2.2.2
  have hρ := hG.2.2.2.2.2.1 i
  have hπ := hY.1
  have hp := Book.pathOK_of P 𝔽 W hG hx hπ hY.2.1
  have hT : ∀ M : ℕ, (0 : ℝ≥0) < (M : ℝ≥0) + 1 := fun M => by positivity
  have hpvI : ∀ (T : ℝ≥0) n, Integrable
      (fun ω => pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T) P :=
    fun T n => (piece_game_eq P 𝔽 W hW G hG V δ hV x hx i Y hY n T).1
  have hpv0 : ∀ (T : ℝ≥0) n,
      ∫ ω, pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n T ∂P = 0 :=
    fun T n => (piece_game_eq P 𝔽 W hW G hG V δ hV x hx i Y hY n T).2
  have hΨ : ∀ ω (T : ℝ≥0) n, pA G x π (pathOf Y ω) n T → 1 ≤ n →
      Book.uu G x π (pathOf Y ω) V i T n + Book.qq G x π (pathOf Y ω) i T n =
        Book.cc G x π (pathOf Y ω) V i T n :=
    fun ω T n h hn => Book.psi_eq x (pathOf Y ω) i T hV rfl rfl rfl rfl (hp ω).cont
      (hp ω).post (fun n ha => ((hp ω).mem n ha).2) (hp ω).Copen h hn
  have hBd := Book.integrable_Bd (i := i) hW hG hx hY c p
  have hgood := Book.ae_good (i := i) hW hG hx hY
  have hRi : ∀ M : ℕ, ∫ ω, Book.Rinf G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) ∂P = V i x := by
    intro M
    obtain ⟨hR, hlim, hint⟩ := Book.Ri_facts hW hG hx hV hY (hT M)
      (fun n => (hpvI _ n).aestronglyMeasurable)
    have heq : ∀ N ω, Book.Rem G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) N = V i x -
        ∑ n ∈ Finset.range (N + 1),
          pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1) := by
      intro N ω
      have hid := Book.identity i (hp ω).post (hT M) N (V := V)
      have hnn : ∑ n ∈ Finset.range (N + 1),
          (if pA G x π (pathOf Y ω) n ((M : ℝ≥0) + 1) ∧ 1 ≤ n then
            Book.cc G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) n -
              Book.uu G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) n -
              Book.qq G x π (pathOf Y ω) i ((M : ℝ≥0) + 1) n else 0) = 0 := by
        refine Finset.sum_eq_zero (fun n _ => ?_)
        split_ifs with h
        · linarith [hΨ ω _ n h.1 h.2]
        · rfl
      linarith
    have hbd : ∀ N, ∀ᵐ ω ∂P, ‖Book.Rem G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) N‖ ≤
        Book.Bd c p G x π (pathOf Y ω) i := fun N => by
      filter_upwards [hgood] with ω hg
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨Book.Rem_lower i hg.1 hg.2.1 hg.2.2.1 hρ hpoly hg.2.2.2.1 hg.2.2.2.2.1
        hg.2.2.2.2.2 (hT M) (fun n h hn => (hΨ ω _ n h hn).le) N,
        Book.Rem_upper i hg.1 hg.2.1 hg.2.2.1 hρ hpoly hg.2.2.2.1 hg.2.2.2.2.1
        hg.2.2.2.2.2 (hT M) (hΨ ω _) N⟩
    have hsumI : ∀ N, Integrable (fun ω => ∑ n ∈ Finset.range (N + 1),
        pieceVal G x π (pathOf Y ω) (V i) (G.f i) (G.ρ i) n ((M : ℝ≥0) + 1)) P :=
      fun N => integrable_finset_sum _ (fun n _ => hpvI _ n)
    have hRint : ∀ N, ∫ ω, Book.Rem G x π (pathOf Y ω) V i ((M : ℝ≥0) + 1) N ∂P = V i x := by
      intro N
      simp_rw [heq N]
      rw [integral_sub (integrable_const _) (hsumI N), integral_const,
        integral_finset_sum _ (fun n _ => hpvI _ n)]
      simp [hpv0]
    have hlimI := tendsto_integral_of_dominated_convergence _ hR hBd hbd hlim
    simp_rw [hRint] at hlimI
    exact (tendsto_nhds_unique hlimI tendsto_const_nhds)
  have := Book.tendsto_int_Ri hW hG hx hV hY (fun M n => (hpvI _ n).aestronglyMeasurable)
  simp_rw [hRi] at this
  exact tendsto_nhds_unique tendsto_const_nhds this

end IG
end


