-- Prove2me | solution 1 for NondualStable.Optimization.nonsmooth_optimization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:46:48.289769+00:00
-- url     : https://prove2.me/submissions/ceba0dca-d000-4a5f-a1ef-61382c7d5fd8

import Definitions.hex_30.hex_09.Def_NSP_U4
import Definitions.hex_30.hex_05.Def_NSP_U5
import Definitions.hex_47.hex_85.Def_NSP_U6
import Definitions.hex_92.hex_64.Def_NSP_P7

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI
namespace MAIN

variable {d : ℕ}

noncomputable def mkConsts (p q : ℝ≥0∞) (Cm κ : ℝ) : Consts :=
  { pr := p.toReal, qr := (min q 2).toReal, q2 := decide (2 ≤ q),
    D0 := ⌈2 / ((min q 2).toReal - 1)⌉₊ + 1, cE := κ * (Cm + 1) + 1, kSG := 100 }

theorem p_toReal_ge (p q : ℝ≥0∞) (hpq : admissible p q) : 1 ≤ p.toReal ∧ p.toReal ≤ 2 ∧ p ≠ ⊤ := by
  obtain ⟨h1, -, h2, -⟩ := hpq
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top (by simp) h2
  refine ⟨?_, ?_, hpt⟩
  · have := ENNReal.toReal_mono hpt h1; simpa using this
  · have := ENNReal.toReal_mono (by simp) h2; simpa using this

theorem qr_facts (p q : ℝ≥0∞) (hpq : admissible p q) :
    1 < (min q 2).toReal ∧ (min q 2).toReal ≤ 2 ∧ p.toReal ≤ (min q 2).toReal := by
  obtain ⟨h1, hpq', h2, hq⟩ := hpq
  have hmt : min q 2 ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · have h1m : (1 : ℝ≥0∞) < min q 2 := lt_min hq (by norm_num)
    have := (ENNReal.toReal_lt_toReal (by simp) hmt).2 h1m
    simpa using this
  · have := ENNReal.toReal_mono (by simp) (min_le_right q 2); simpa using this
  · exact ENNReal.toReal_mono hmt (le_min hpq' h2)

theorem mkConsts_WF (p q : ℝ≥0∞) (hpq : admissible p q) (Cm κ : ℝ) (hCm : 0 < Cm) (hκ : 0 < κ) :
    (mkConsts p q Cm κ).WF := by
  obtain ⟨hp1, -, -⟩ := p_toReal_ge p q hpq
  obtain ⟨hq1, hq2, hpq'⟩ := qr_facts p q hpq
  refine ⟨hp1, hpq', hq2, hq1, ?_, ?_, ?_, le_refl _⟩
  · intro h
    have h2 : (2 : ℝ≥0∞) ≤ q := by simpa [mkConsts] using h
    show (min q 2).toReal = 2
    rw [min_eq_right h2]; simp
  · show 2 ≤ ((min q 2).toReal - 1) * ((⌈2 / ((min q 2).toReal - 1)⌉₊ + 1 : ℕ) : ℝ)
    have hpos : 0 < (min q 2).toReal - 1 := by linarith
    have hc := Nat.le_ceil (2 / ((min q 2).toReal - 1))
    push_cast
    have : 2 ≤ ((min q 2).toReal - 1) * (⌈2 / ((min q 2).toReal - 1)⌉₊ : ℝ) := by
      calc (2 : ℝ) = ((min q 2).toReal - 1) * (2 / ((min q 2).toReal - 1)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hpos.le
    nlinarith
  · show 1 ≤ κ * (Cm + 1) + 1
    have : 0 ≤ κ * (Cm + 1) := by positivity
    linarith

theorem mkConsts_Fits (p q : ℝ≥0∞) (Cm κ : ℝ) : (mkConsts p q Cm κ).Fits p q := by
  refine ⟨rfl, rfl, ?_⟩
  simp [mkConsts]

theorem lpNorm_zero' (r : ℝ≥0∞) (hr : 1 ≤ r) : lpNorm r (0 : Vec d) = 0 := by
  haveI : Fact (1 ≤ r) := ⟨hr⟩
  show ‖(WithLp.toLp r (0 : Vec d) : PiLp r (fun _ : Fin d => ℝ))‖ = 0
  simp

theorem lpNorm_nonneg' (r : ℝ≥0∞) (hr : 1 ≤ r) (x : Vec d) : 0 ≤ lpNorm r x := by
  haveI : Fact (1 ≤ r) := ⟨hr⟩
  show 0 ≤ ‖(WithLp.toLp r x : PiLp r (fun _ : Fin d => ℝ))‖
  exact norm_nonneg _

theorem lpNorm_sub_le' (r : ℝ≥0∞) (hr : 1 ≤ r) (x y : Vec d) :
    lpNorm r (x - y) ≤ lpNorm r x + lpNorm r y := by
  haveI : Fact (1 ≤ r) := ⟨hr⟩
  show ‖(WithLp.toLp r (x - y) : PiLp r (fun _ : Fin d => ℝ))‖ ≤
    ‖(WithLp.toLp r x : PiLp r (fun _ : Fin d => ℝ))‖ + ‖(WithLp.toLp r y : PiLp r (fun _ : Fin d => ℝ))‖
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem lpNorm_smul' (r : ℝ≥0∞) (hr : 1 ≤ r) (c : ℝ) (x : Vec d) :
    lpNorm r (c • x) = |c| * lpNorm r x := by
  haveI : Fact (1 ≤ r) := ⟨hr⟩
  show ‖(WithLp.toLp r (c • x) : PiLp r (fun _ : Fin d => ℝ))‖ =
    |c| * ‖(WithLp.toLp r x : PiLp r (fun _ : Fin d => ℝ))‖
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem lpNorm_continuous' (r : ℝ≥0∞) (hr : 1 ≤ r) : Continuous (lpNorm r : Vec d → ℝ) := by
  haveI : Fact (1 ≤ r) := ⟨hr⟩
  show Continuous (fun x : Vec d => ‖(WithLp.toLp r x : PiLp r (fun _ : Fin d => ℝ))‖)
  exact continuous_norm.comp (PiLp.continuous_toLp r _)

theorem lpNorm_eq_zero' (r : ℝ≥0∞) (hr : 1 ≤ r) (x : Vec d) : lpNorm r x = 0 ↔ x = 0 := by
  haveI : Fact (1 ≤ r) := ⟨hr⟩
  show ‖(WithLp.toLp r x : PiLp r (fun _ : Fin d => ℝ))‖ = 0 ↔ x = 0
  rw [norm_eq_zero]
  constructor
  · intro h
    have := congrArg (WithLp.ofLp) h
    simpa using this
  · intro h; subst h; simp

theorem objective_continuous (q : ℝ≥0∞) (hq : 1 ≤ q) (G : ℝ) (f : Vec d → ℝ)
    (hf : Objective q G f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous (fun y : Vec d => G * lpNorm q (y - x)) :=
    continuous_const.mul ((lpNorm_continuous' q hq).comp (continuous_id.sub continuous_const))
  have h0 : Filter.Tendsto (fun y : Vec d => G * lpNorm q (y - x)) (nhds x) (nhds 0) := by
    have := hc.tendsto x
    simpa [lpNorm_zero' q hq] using this
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun y => dist_nonneg) (fun y => ?_) h0
  rw [Real.dist_eq]
  exact hf.2 y x

theorem ball_compact (p : ℝ≥0∞) (hp : 1 ≤ p) (R : ℝ) : IsCompact (ball p R : Set (Vec d)) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (lpNorm_continuous' p hp) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Vec d)]
    refine ⟨max R 0, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro i
    rw [Real.norm_eq_abs]
    exact le_trans (abs_le_lpNorm p hp x i) (le_trans hx (le_max_left _ _))

theorem zero_mem_ball (p : ℝ≥0∞) (hp : 1 ≤ p) (R : ℝ) (hR : 0 ≤ R) : (0 : Vec d) ∈ ball p R := by
  show lpNorm p 0 ≤ R
  rw [lpNorm_zero' p hp]; exact hR

theorem lpNorm_le_of_le (p q : ℝ≥0∞) (hpq : admissible p q) (x : Vec d) :
    lpNorm q x ≤ lpNorm p x := by
  obtain ⟨hp1, hp2, hpt⟩ := p_toReal_ge p q hpq
  have h := lpNorm_le_nrm q hp1 (by rw [ENNReal.ofReal_toReal hpt]; exact hpq.2.1) x
  rwa [nrm_eq_lpNorm hp1, ENNReal.ofReal_toReal hpt] at h

theorem rate_le_one (p q : ℝ≥0∞) (hpq : admissible p q) : rate p q ≤ 1 := by
  unfold rate recip
  have h1 : p⁻¹.toReal ≤ 1 := by
    have : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hpq.1
    have := ENNReal.toReal_mono (by simp) this
    simpa using this
  have h2 : 0 ≤ max (q⁻¹.toReal - 1 / 2) 0 := le_max_right _ _
  linarith

theorem logFactor_ge_one (d T : ℕ) : 1 ≤ logFactor d T := by
  unfold logFactor
  have h1 : 0 ≤ Real.log (2 * (d : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)
  have h2 : 0 ≤ Real.log (2 + (T : ℝ)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith)
  linarith

theorem budget_big (p q : ℝ≥0∞) (hpq : admissible p q) (B : ℝ) (T0 T : ℕ) (hB : 2 * T0 + 2 ≤ B)
    (hT : 2 ≤ T) (hTT : T < T0) (d : ℕ) :
    2 ≤ B * (T : ℝ) ^ (-rate p q) * logFactor d T ^ 2 := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans (by norm_num) hT)
  have hr := rate_le_one p q hpq
  have hpow : (T : ℝ) ^ (-(1 : ℝ)) ≤ (T : ℝ) ^ (-rate p q) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hinv : (T : ℝ) ^ (-(1 : ℝ)) = 1 / T := by
    rw [Real.rpow_neg_one]; ring
  have hlf : 1 ≤ logFactor d T ^ 2 := one_le_pow₀ (logFactor_ge_one d T)
  have hTpos : (0 : ℝ) < T := by linarith
  have hTT' : (T : ℝ) ≤ T0 := by exact_mod_cast hTT.le
  have hB0 : 0 ≤ B := by
    have : (0 : ℝ) ≤ 2 * T0 + 2 := by positivity
    linarith
  have key : 2 ≤ B * (1 / T) := by
    rw [mul_one_div, le_div_iff₀ hTpos]
    nlinarith
  calc (2 : ℝ) ≤ B * (1 / T) := key
    _ ≤ B * (T : ℝ) ^ (-rate p q) := by
        rw [← hinv]; exact mul_le_mul_of_nonneg_left hpow hB0
    _ = B * (T : ℝ) ^ (-rate p q) * 1 := by ring
    _ ≤ B * (T : ℝ) ^ (-rate p q) * logFactor d T ^ 2 :=
        mul_le_mul_of_nonneg_left hlf (by positivity)

theorem measurable_best (P : AP) (O : Oracle d) (hO : OracleMeasurable O) (k : ℕ) :
    Measurable (fun ω : Tape => (aRun P O ω k).best) := by
  have h := meas_run P O hO k
  have hp : Measurable (fun s : AState d => s.best) := by
    have : Measurable (fun s : AState d => AState.enc s) :=
      Measurable.of_comap_le le_rfl
    exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp this)))))
  exact hp.comp h

end MAIN
end NSI

open NSI NSI.MAIN in
theorem solution (p q : ℝ≥0∞) (hpq : admissible p q) :
    ∃ B C : ℝ, ∃ j k : ℕ, ∃ P : Program, 0 < B ∧ 0 < C ∧
      ∀ d T : ℕ, 0 < d → 2 ≤ T →
      ∀ G R δ : ℝ, 0 ≤ G → 0 ≤ R → 0 < δ → δ < 1 →
      ∃ fuel : ℕ, (fuel : ℝ) ≤ operationBudget C k d T δ ∧
      ∀ f : Vec d → ℝ, Objective q G f →
      ∀ O : Oracle d, ValidOracle p q G R f O → OracleMeasurable O →
        (∃ v : ℝ, Minimum (ball p R) f v) ∧
        (∀ ω : Tape,
          let s := execute P T G R 0 δ O ω fuel
          Safe p R T s ∧ (s.operations : ℝ) ≤ operationBudget C k d T δ ∧
          (G * R = 0 → s.history.length = 0)) ∧
        MeasurableSet {ω | Accurate p R (errorBudget B j (rate p q) d T G R) f
          (execute P T G R 0 δ O ω fuel)} ∧
        tapeLaw {ω | Accurate p R (errorBudget B j (rate p q) d T G R) f
          (execute P T G R 0 δ O ω fuel)} ≥ ENNReal.ofReal (1 - δ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := hpq.1
  have hq1 : (1 : ℝ≥0∞) ≤ q := le_trans hpq.1 hpq.2.1
  obtain ⟨κ, hκ, hph⟩ := phase_spec p q hpq
  obtain ⟨hqr1, -, -⟩ := qr_facts p q hpq
  obtain ⟨Cm, hCm, hmov⟩ := movement_thm (((min q 2).toReal - 1) / 2) (by linarith)
  set c := mkConsts p q Cm κ with hc_def
  have hWF := mkConsts_WF p q hpq Cm κ hCm hκ
  have hFits := mkConsts_Fits p q Cm κ
  obtain ⟨T0, hT0⟩ := hph Cm hCm c hWF hFits hmov (by
    show κ * (Cm + 1) ≤ κ * (Cm + 1) + 1
    linarith)
  obtain ⟨B1, hB1, hbud⟩ := err_budget p q hpq c hWF hFits
  obtain ⟨P, Cp, kp, hCp, hprog⟩ := prog_spec c hWF
  set B : ℝ := max B1 (2 * T0 + 2) with hB_def
  refine ⟨B, Cp, 2, kp, P, lt_of_lt_of_le hB1 (le_max_left _ _), hCp, ?_⟩
  intro d T hd hT G R δ hG hR hδ hδ1
  obtain ⟨fuel, hfuel, hrun⟩ := hprog d T G R δ hd hT hG hR hδ hδ1
  refine ⟨fuel, hfuel, ?_⟩
  intro f hf O hO hOm
  have hfc : Continuous f := objective_continuous q hq1 G f hf
  set E := errorBudget B 2 (rate p q) d T G R with hE_def
  refine ⟨?_, ?_, ?_⟩
  ·
    obtain ⟨x, hx, hmin⟩ := (ball_compact p hp1 R).exists_isMinOn ⟨0, zero_mem_ball p hp1 R hR⟩
      hfc.continuousOn
    exact ⟨f x, ⟨x, hx, rfl⟩, fun y hy => hmin hy⟩
  · intro ω
    obtain ⟨hst, hfa, hops, hzero, hpos⟩ := hrun O ω
    refine ⟨?_, hops, fun h => by rw [(hzero h).1]; rfl⟩
    by_cases hGR : 0 < G ∧ 0 < R
    · obtain ⟨hh, ell, hout⟩ := hpos hGR.1 hGR.2
      obtain ⟨hl, hpts, hb⟩ := safe_spec p q hpq c hWF hFits d T G R δ hd hT hGR.1 hGR.2 hδ hδ1 O ω
      exact ⟨hst, hfa, by rw [hh]; exact hl, by rw [hh]; exact hpts, ell, _, hout, hb⟩
    · have hGR0 : G * R = 0 := by
        rcases lt_or_eq_of_le hG with h1 | h1
        · rcases lt_or_eq_of_le hR with h2 | h2
          · exact absurd ⟨h1, h2⟩ hGR
          · rw [← h2]; ring
        · rw [← h1]; ring
      obtain ⟨hh, ell, hout⟩ := hzero hGR0
      refine ⟨hst, hfa, by rw [hh]; simp, by rw [hh]; simp, ell, 0, hout, zero_mem_ball p hp1 R hR⟩
  · by_cases hGR : 0 < G ∧ 0 < R
    ·
      have hset : {ω | Accurate p R E f (execute P T G R 0 δ O ω fuel)} =
          (fun ω => (aFinal c d T G R δ O ω).best) ⁻¹'
            {x | ∀ y ∈ ball p R, f (R • x) ≤ f y + E} := by
        ext ω
        obtain ⟨-, -, -, -, hpos⟩ := hrun O ω
        obtain ⟨-, ell, hout⟩ := hpos hGR.1 hGR.2
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Accurate, hout, Option.some.injEq,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, _, ⟨-, rfl⟩, h⟩; exact h
        · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
      have hclosed : IsClosed {x : Vec d | ∀ y ∈ ball p R, f (R • x) ≤ f y + E} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun y => isClosed_iInter fun _ =>
          isClosed_le (hfc.comp (continuous_const_smul R)) continuous_const
      have hmeas : MeasurableSet {ω | Accurate p R E f (execute P T G R 0 δ O ω fuel)} := by
        rw [hset]
        exact measurable_best _ O hOm _ hclosed.measurableSet
      refine ⟨hmeas, ?_⟩
      by_cases hTT : T0 ≤ T
      · have hsub : {ω | ¬ GoodRun (mkAP c d T G R δ) O ω} ⊇
            {ω | Accurate p R E f (execute P T G R 0 δ O ω fuel)}ᶜ := by
          intro ω hω
          simp only [Set.mem_compl_iff] at hω
          simp only [Set.mem_setOf_eq]
          intro hgood
          apply hω
          rw [hset]
          intro y hy
          have h1 := hT0 d T hd hTT hT G R δ hGR.1 hGR.2 hδ hδ1 f hf O hO ω hgood y hy
          have h2 := hbud d T hd hT G R δ hGR.1 hGR.2 hδ hδ1
          have hGRp : 0 ≤ G * R := by have := hGR.1; have := hGR.2; positivity
          have h3 : G * R * ((mkAP c d T G R δ).eps + 2 / T) ≤ E := by
            rw [hE_def]
            unfold errorBudget
            calc G * R * ((mkAP c d T G R δ).eps + 2 / T)
                ≤ G * R * (B1 * (T : ℝ) ^ (-rate p q) * logFactor d T ^ 2) :=
                  mul_le_mul_of_nonneg_left h2 hGRp
              _ ≤ G * R * (B * (T : ℝ) ^ (-rate p q) * logFactor d T ^ 2) := by
                  apply mul_le_mul_of_nonneg_left _ hGRp
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
              _ = B * G * R * (T : ℝ) ^ (-rate p q) * logFactor d T ^ 2 := by ring
          linarith
        have hle := measure_mono (μ := tapeLaw) hsub
        have hgood := prob_good c hWF d T G R δ hd hT hGR.1 hGR.2 hδ hδ1 O hOm
        have : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance
        rw [prob_compl_eq_one_sub hmeas] at hle
        have hfin : tapeLaw {ω | Accurate p R E f (execute P T G R 0 δ O ω fuel)} ≤ 1 :=
          prob_le_one
        rw [ge_iff_le, ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
        have := le_trans hle hgood
        rw [tsub_le_iff_right] at this ⊢
        rw [add_comm]; exact this
      ·
        rw [not_le] at hTT
        have hall : {ω | Accurate p R E f (execute P T G R 0 δ O ω fuel)} = Set.univ := by
          rw [hset]
          ext ω
          simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro y hy
          obtain ⟨-, -, hb⟩ := safe_spec p q hpq c hWF hFits d T G R δ hd hT hGR.1 hGR.2 hδ hδ1 O ω
          have hlip := hf.2 (R • (aFinal c d T G R δ O ω).best) y
          have hq : lpNorm q (R • (aFinal c d T G R δ O ω).best - y) ≤ R + R := by
            calc lpNorm q (R • (aFinal c d T G R δ O ω).best - y)
                ≤ lpNorm q (R • (aFinal c d T G R δ O ω).best) + lpNorm q y :=
                  lpNorm_sub_le' q hq1 _ _
              _ ≤ lpNorm p (R • (aFinal c d T G R δ O ω).best) + lpNorm p y :=
                  add_le_add (lpNorm_le_of_le p q hpq _) (lpNorm_le_of_le p q hpq _)
              _ ≤ R + R := add_le_add hb hy
          have hbig := budget_big p q hpq B T0 T (le_max_right _ _) hT hTT d
          have hE2 : 2 * (G * R) ≤ E := by
            rw [hE_def]; unfold errorBudget
            have hGRp : 0 ≤ G * R := by have := hGR.1; have := hGR.2; positivity
            calc 2 * (G * R) ≤ (B * (T : ℝ) ^ (-rate p q) * logFactor d T ^ 2) * (G * R) :=
                  mul_le_mul_of_nonneg_right hbig hGRp
              _ = B * G * R * (T : ℝ) ^ (-rate p q) * logFactor d T ^ 2 := by ring
          have : f (R • (aFinal c d T G R δ O ω).best) - f y ≤ G * (R + R) :=
            le_trans (le_abs_self _) (le_trans hlip (mul_le_mul_of_nonneg_left hq hG))
          linarith
        rw [hall] at hmeas ⊢
        have : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance
        rw [measure_univ]
        exact ENNReal.ofReal_le_one.2 (by linarith)
    ·
      have hGR0 : G * R = 0 := by
        rcases lt_or_eq_of_le hG with h1 | h1
        · rcases lt_or_eq_of_le hR with h2 | h2
          · exact absurd ⟨h1, h2⟩ hGR
          · rw [← h2]; ring
        · rw [← h1]; ring
      have hE0 : E = 0 := by
        rw [hE_def]; unfold errorBudget
        have : B * G * R = B * (G * R) := by ring
        rw [this, hGR0]; ring
      have hall : {ω | Accurate p R E f (execute P T G R 0 δ O ω fuel)} = Set.univ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        obtain ⟨-, -, -, hzero, -⟩ := hrun O ω
        obtain ⟨-, ell, hout⟩ := hzero hGR0
        refine ⟨ell, 0, hout, fun y hy => ?_⟩
        rw [hE0, add_zero]
        rcases mul_eq_zero.1 hGR0 with h | h
        · have := hf.2 0 y
          rw [h, zero_mul] at this
          have := abs_nonpos_iff.1 this
          linarith
        · have hy0 : y = 0 := by
            have : lpNorm p y ≤ 0 := by rw [← h]; exact hy
            exact (lpNorm_eq_zero' p hp1 y).1 (le_antisymm this (lpNorm_nonneg' p hp1 y))
          rw [hy0]
      rw [hall]
      refine ⟨MeasurableSet.univ, ?_⟩
      have : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance
      rw [measure_univ]
      exact ENNReal.ofReal_le_one.2 (by linarith)
end
