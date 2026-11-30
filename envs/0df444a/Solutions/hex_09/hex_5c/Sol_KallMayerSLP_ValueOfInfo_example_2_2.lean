-- Prove2me | solution 1 for KallMayerSLP.ValueOfInfo.example_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:43:26.02405+00:00
-- url     : https://prove2.me/submissions/9fe22119-47e4-4091-9855-41d9ca8f29bd

import Mathlib
import Definitions.hex_aa.hex_c3.Def_KallMayerSLP_ValueOfInfo_EVPI
import Definitions.hex_f4.hex_70.Def_KallMayerSLP_ValueOfInfo_VSS
import Definitions.hex_d2.hex_b3.Def_KallMayerSLP_ValueOfInfo_IsEVOptimal

open MeasureTheory Matrix
open KallMayerSLP.ValueOfInfo

namespace KMEx22

noncomputable def μ0 : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ENNReal) • Measure.dirac ![1, 2] + (1 / 2 : ENNReal) • Measure.dirac ![3, 12]

noncomputable def P0 : TwoStageSLP 2 1 0 2 1 :=
  TwoStageSLP.ofRandomTh 0 0 ![2] 0 ![!![1], 0] !![1, -1] 0 ![0, ![1]] ![1, 0]

lemma P0_T (ξ : Fin 2 → ℝ) (x : Fin 1 → ℝ) : (P0.T ξ *ᵥ x) 0 = ξ 0 * x 0 := by
  simp [P0, TwoStageSLP.T, TwoStageSLP.ofRandomTh, mulVec, dotProduct, Fin.sum_univ_two]

lemma P0_h (ξ : Fin 2 → ℝ) : P0.h ξ 0 = ξ 1 := by
  simp [P0, TwoStageSLP.h, TwoStageSLP.ofRandomTh, Fin.sum_univ_two]

lemma P0_W (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ) : (P0.W ξ *ᵥ y) 0 = y 0 - y 1 := by
  simp [P0, TwoStageSLP.W, TwoStageSLP.ofRandomTh, mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma P0_q (ξ : Fin 2 → ℝ) (y : Fin 2 → ℝ) : P0.q ξ ⬝ᵥ y = y 0 := by
  simp [P0, TwoStageSLP.q, TwoStageSLP.ofRandomTh, dotProduct, Fin.sum_univ_two]

lemma P0_c (x : Fin 1 → ℝ) : P0.c ⬝ᵥ x = 2 * x 0 := by
  simp [P0, TwoStageSLP.ofRandomTh, dotProduct]

lemma P0_A (x : Fin 1 → ℝ) : P0.A *ᵥ x = P0.b := funext fun i => Fin.elim0 i

/-- recourse value. -/
lemma recourse_eq (x : Fin 1 → ℝ) (ξ : Fin 2 → ℝ) :
    recourse P0 x ξ = ((max (ξ 1 - ξ 0 * x 0) 0 : ℝ) : EReal) := by
  set t := ξ 1 - ξ 0 * x 0
  unfold recourse StochasticProg.RecourseKKT.secondStageValue
  have hmem : ∀ y : Fin 2 → ℝ, (P0.W ξ *ᵥ y = P0.h ξ - P0.T ξ *ᵥ x) ↔ y 0 - y 1 = t := by
    intro y
    constructor
    · intro h; have := congrFun h 0; rw [P0_W, Pi.sub_apply, P0_h, P0_T] at this; exact this
    · intro h; funext i; fin_cases i; simp only [Fin.zero_eta, Fin.isValue]
      rw [P0_W, Pi.sub_apply, P0_h, P0_T]; exact h
  apply le_antisymm
  · apply sInf_le
    refine ⟨![max t 0, max t 0 - t], ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp
    · rw [hmem]; simp
    · show ((P0.q ξ ⬝ᵥ _ : ℝ) : EReal) = _; rw [P0_q]; simp
  · apply le_sInf
    rintro _ ⟨y, ⟨hy, hW⟩, rfl⟩
    rw [hmem] at hW
    show _ ≤ ((P0.q ξ ⬝ᵥ y : ℝ) : EReal); rw [P0_q, EReal.coe_le_coe_iff]
    have h0 := hy 0; have h1 := hy 1
    simp only [Pi.zero_apply] at h0 h1
    exact max_le (by linarith) h0


lemma gamma_feas (ξ : Fin 2 → ℝ) (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    (P0.T ξ *ᵥ x + P0.W ξ *ᵥ y = P0.h ξ) ↔ ξ 0 * x 0 + (y 0 - y 1) = ξ 1 := by
  constructor
  · intro h; have := congrFun h 0; rw [Pi.add_apply, P0_W, P0_h, P0_T] at this; exact this
  · intro h; funext i; fin_cases i; simp only [Fin.zero_eta, Fin.isValue]
    rw [Pi.add_apply, P0_W, P0_h, P0_T]; exact h

lemma gamma_eq (ξ : Fin 2 → ℝ) (v : ℝ)
    (hlb : ∀ x0 y0 y1 : ℝ, 0 ≤ x0 → 0 ≤ y0 → 0 ≤ y1 → ξ 0 * x0 + (y0 - y1) = ξ 1 →
      v ≤ 2 * x0 + y0)
    (x0 y0 y1 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ y0) (h2 : 0 ≤ y1)
    (hc : ξ 0 * x0 + (y0 - y1) = ξ 1) (hv : 2 * x0 + y0 = v) :
    gamma P0 ξ = (v : EReal) := by
  unfold gamma
  apply le_antisymm
  · apply sInf_le
    refine ⟨(![x0], ![y0, y1]), ⟨P0_A _, ?_, ?_, ?_⟩, ?_⟩
    · rw [gamma_feas]; simpa using hc
    · intro i; fin_cases i; simpa using h0
    · intro i; fin_cases i <;> simp [h1, h2]
    · show ((P0.c ⬝ᵥ _ + P0.q ξ ⬝ᵥ _ : ℝ) : EReal) = _
      rw [P0_c, P0_q]; simp [← hv]
  · apply le_sInf
    rintro _ ⟨p, ⟨-, hTW, hx, hy⟩, rfl⟩
    rw [gamma_feas] at hTW
    show _ ≤ ((P0.c ⬝ᵥ _ + P0.q ξ ⬝ᵥ _ : ℝ) : EReal)
    rw [P0_c, P0_q, EReal.coe_le_coe_iff]
    exact hlb _ _ _ (hx 0) (hy 0) (hy 1) hTW

lemma half_eq : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos two_pos]; simp

lemma eExp_μ0 (f : (Fin 2 → ℝ) → EReal) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hfa : f ![1, 2] = u) (hfb : f ![3, 12] = v) :
    eExp μ0 f = ((u / 2 + v / 2 : ℝ) : EReal) := by
  have hp : ∫⁻ ξ, (f ξ).toENNReal ∂μ0 = ENNReal.ofReal (u / 2 + v / 2) := by
    unfold μ0
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, hfa, hfb, smul_eq_mul, smul_eq_mul]
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top u), EReal.toReal_coe,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top v), EReal.toReal_coe, half_eq,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hn : ∫⁻ ξ, (-f ξ).toENNReal ∂μ0 = 0 := by
    unfold μ0
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, hfa, hfb, EReal.toENNReal_of_nonpos, EReal.toENNReal_of_nonpos]
    · simp
    · rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.2 (by linarith)
    · rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.2 (by linarith)
  unfold eExp
  rw [hp, hn, if_neg ENNReal.ofReal_ne_top, EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity)]
  simp

lemma xiBar_μ0 : xiBar μ0 = ![2, 7] := by
  have hi : ∀ (j : Fin 2) (a : Fin 2 → ℝ),
      Integrable (fun ξ : Fin 2 → ℝ => ξ j) ((1 / 2 : ENNReal) • Measure.dirac a) :=
    fun j a => (integrable_dirac enorm_lt_top).smul_measure (by simp)
  funext j
  unfold xiBar μ0
  rw [integral_add_measure (hi j _) (hi j _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  fin_cases j <;> simp <;> norm_num

lemma value_eq (x : Fin 1 → ℝ) :
    ((P0.c ⬝ᵥ x : ℝ) : EReal) + eExp μ0 (fun ξ => recourse P0 x ξ) =
      ((2 * x 0 + (max (2 - x 0) 0 / 2 + max (12 - 3 * x 0) 0 / 2) : ℝ) : EReal) := by
  rw [eExp_μ0 _ (max (2 - x 0) 0) (max (12 - 3 * x 0) 0) (le_max_right _ _) (le_max_right _ _),
    P0_c, ← EReal.coe_add]
  · rw [recourse_eq]; simp
  · rw [recourse_eq]; simp


lemma EV_eq : EV P0 μ0 = ((7 : ℝ) : EReal) := by
  unfold EV
  rw [xiBar_μ0]
  refine gamma_eq _ 7 (fun x0 y0 y1 h0 h1 h2 hc => ?_) (7 / 2) 0 0 (by norm_num) le_rfl le_rfl
    (by simp; norm_num) (by norm_num)
  simp at hc; linarith

lemma gamma_a : gamma P0 ![1, 2] = ((2 : ℝ) : EReal) := by
  refine gamma_eq _ 2 (fun x0 y0 y1 h0 h1 h2 hc => ?_) 0 2 0 le_rfl (by norm_num) le_rfl
    (by simp) (by norm_num)
  simp at hc; linarith

lemma gamma_b : gamma P0 ![3, 12] = ((8 : ℝ) : EReal) := by
  refine gamma_eq _ 8 (fun x0 y0 y1 h0 h1 h2 hc => ?_) 4 0 0 (by norm_num) le_rfl le_rfl
    (by simp; norm_num) (by norm_num)
  simp at hc; linarith

lemma WS_eq : WS P0 μ0 = ((5 : ℝ) : EReal) := by
  unfold WS
  rw [eExp_μ0 _ 2 8 (by norm_num) (by norm_num) gamma_a gamma_b]
  norm_num

lemma RS_eq : RS P0 μ0 = ((7 : ℝ) : EReal) := by
  unfold RS
  apply le_antisymm
  · refine le_trans (iInf₂_le ![2] ⟨P0_A _, fun i => by fin_cases i; simp⟩) (le_of_eq ?_)
    rw [value_eq]; norm_num
  · refine le_iInf₂ fun x hx => ?_
    rw [value_eq, EReal.coe_le_coe_iff]
    have := le_max_left (2 - x 0) 0
    have := le_max_left (12 - 3 * x 0) 0
    linarith

lemma EEV_eq : EEV P0 μ0 ![7 / 2] = ((31 / 4 : ℝ) : EReal) := by
  unfold EEV
  rw [value_eq]; norm_num

lemma isEVOpt : IsEVOptimal P0 μ0 ![7 / 2] := by
  refine ⟨0, P0_A _, ?_, fun i => by fin_cases i; simp; norm_num, le_rfl, ?_⟩
  · rw [gamma_feas, xiBar_μ0]; simp; norm_num
  · rw [EV_eq, P0_c, P0_q]; exact congrArg _ (by simp; norm_num)

lemma main :
    EV P0 μ0 = 7 ∧ IsEVOptimal P0 μ0 ![7 / 2] ∧ EEV P0 μ0 ![7 / 2] = 31 / 4 ∧
      RS P0 μ0 = 7 ∧
      ((P0.c ⬝ᵥ ![2] : ℝ) : EReal) + eExp μ0 (fun ξ => recourse P0 ![2] ξ) = 7 ∧
      recourse P0 ![2] ![1, 2] = 0 ∧ recourse P0 ![2] ![3, 12] = 6 ∧
      WS P0 μ0 = 5 ∧ EVPI P0 μ0 = 2 ∧
      EVPI P0 μ0 > EEV P0 μ0 ![7 / 2] - EV P0 μ0 := by
  have hEVPI : EVPI P0 μ0 = ((2 : ℝ) : EReal) := by
    unfold EVPI; rw [RS_eq, WS_eq, ← EReal.coe_sub]; norm_num
  refine ⟨?_, isEVOpt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EV_eq]; norm_cast
  · rw [EEV_eq, EReal.coe_div]; norm_cast
  · rw [RS_eq]; norm_cast
  · rw [value_eq]; norm_num; norm_cast
  · rw [recourse_eq]; norm_num
  · rw [recourse_eq]; norm_num; norm_cast
  · rw [WS_eq]; norm_cast
  · rw [hEVPI]; norm_cast
  · rw [hEVPI, EEV_eq, EV_eq, ← EReal.coe_sub, gt_iff_lt, EReal.coe_lt_coe_iff]; norm_num

end KMEx22

theorem solution :
    let μ : Measure (Fin 2 → ℝ) :=
      (1 / 2 : ENNReal) • Measure.dirac ![1, 2] + (1 / 2 : ENNReal) • Measure.dirac ![3, 12]
    let P : TwoStageSLP 2 1 0 2 1 :=
      TwoStageSLP.ofRandomTh 0 0 ![2] 0 ![!![1], 0] !![1, -1] 0 ![0, ![1]] ![1, 0]
    EV P μ = 7 ∧ IsEVOptimal P μ ![7 / 2] ∧ EEV P μ ![7 / 2] = 31 / 4 ∧
      RS P μ = 7 ∧
      ((P.c ⬝ᵥ ![2] : ℝ) : EReal) + eExp μ (fun ξ => recourse P ![2] ξ) = 7 ∧
      recourse P ![2] ![1, 2] = 0 ∧ recourse P ![2] ![3, 12] = 6 ∧
      WS P μ = 5 ∧ EVPI P μ = 2 ∧
      EVPI P μ > EEV P μ ![7 / 2] - EV P μ :=
  KMEx22.main
