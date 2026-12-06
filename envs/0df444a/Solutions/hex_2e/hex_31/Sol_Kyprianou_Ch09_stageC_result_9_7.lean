-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_7
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:53:42.301947+00:00
-- url     : https://prove2.me/submissions/b1c84d06-04a5-4b04-9c18-479e9dffdd7a

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_b5.hex_b3.Thm_Kyprianou_Ch09_stageC_result_9_10
import Theorems.hex_c8.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
import Theorems.hex_37.hex_ad.Thm_Kyprianou_Ch09_AppellLane_appellOptimalFromSigns
import Theorems.hex_07.hex_1c.Thm_Kyprianou_Ch09_AppellLane_appellShiftedMeanValueAE
import Theorems.hex_b9.hex_b1.Thm_Kyprianou_Ch09_AppellLane_appellCandidateFit
import Theorems.hex_4f.hex_7b.Thm_Kyprianou_Ch09_AppellLane_convexSourcePowerValue
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_83.hex_ab.Thm_Kyprianou_Ch09_AppellLane_noAtomOfExpSupIffRegularAbove
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09
open scoped NNReal ENNReal Topology

private theorem outerExpTopNull {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (q : ℝ) (hq : 0 < q) (e : E → WithTop ℝ≥0)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ)))) :
    ν {u | e u = ⊤} = 0 := by
  apply eq_bot_iff.mpr
  have h : Tendsto (fun t : ℕ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
      atTop (𝓝 0) := by
    have hn : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlin := hn.const_mul_atTop_of_neg (neg_lt_zero.mpr hq)
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp hlin)
  refine ge_of_tendsto h (Eventually.of_forall fun n => ?_)
  rw [← NNReal.coe_natCast, ← hexp]
  apply measure_mono
  intro u hu
  change e u = ⊤ at hu
  simp [hu]


/-- Exact Theorem 9.7, with the derivative-times-atom test and its
regularity interpretation when the derivative is nonzero. -/
theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ) (z : ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q)
    (hRoot : 0 ≤ z ∧ (Q n).eval z = 0 ∧
      ∀ y : ℝ, 0 ≤ y → (Q n).eval y = 0 → y ≤ z),
    let v := fun x : ℝ =>
      B1.optionValue P F X (B1.powerGain n) q x (fun _ => 0)
    let atom := ((P.prod ν)
      {pair : Ω × E | B1.expMaximum X e pair = 0}).toReal
    ConvexOn ℝ (Set.univ : Set ℝ) v ∧ ContinuousAt v z ∧
      DifferentiableWithinAt ℝ v (Set.Iic z) z ∧
      DifferentiableWithinAt ℝ v (Set.Ici z) z ∧
      derivWithin v (Set.Iic z) z =
        derivWithin v (Set.Ici z) z -
        (Q n).derivative.eval z * atom ∧
      (B1.SmoothFitAt v z ↔ (Q n).derivative.eval z * atom = 0) ∧
      ((Q n).derivative.eval z ≠ 0 →
        (B1.SmoothFitAt v z ↔ B1.RegularAbove P X)) := by
  intro Ω E _ _ P _ ν _ F X e piJump q n Q z hX hJump hn hq hmoment hExp hQ hRoot v atom
  obtain ⟨z',hz',hroot',hmax',hbelow,habove,hinc⟩ :=
    stageC_result_9_10 P ν F X e piJump q n Q hX hJump hn hq hmoment hExp hQ
  have he : z' = z := le_antisymm (hRoot.2.2 z' hz' hroot') (hmax' z hRoot.1 hRoot.2.1)
  subst z'
  have hG0 (u : ℝ) (hu : z ≤ u) : 0 ≤ (Q n).eval u :=
    hu.eq_or_lt.elim (fun h => by rw [← h, hRoot.2.1])
      (fun h => (habove u h).le)
  let μ := P.prod ν
  let Y := B1.expMaximum X e
  obtain ⟨hY,hY0,_⟩ := stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
    P ν F X e piJump q n Q hX hJump hn hq hmoment hExp hQ
  have hOpt := AppellLane.appellOptimalFromSigns P ν F X e q hX hq hExp hY hY0 Q n hn hQ z hRoot.1
    (fun u hu h => hbelow u hu h.le) hG0 hinc
  have hv : v = fun x => B1.appellCandidateValue P ν X e (Q n) z x :=
    funext fun x => (hOpt x).2.2.1
  obtain ⟨hConv,hCont⟩ := AppellLane.convexSourcePowerValue P F X q n
    ⟨_,(hOpt 0).2.1⟩ (fun x => B1.appellCandidateValue P ν X e (Q n) z x)
    (fun x => (hOpt x).1)
  have hmean := AppellLane.appellShiftedMeanValueAE μ Y n Q hn hY0 hQ
  have hFit := AppellLane.appellCandidateFit μ Y hY hY0 (Q n) z n hRoot.2.1 hmean
  change DifferentiableWithinAt ℝ (fun x => B1.appellCandidateValue P ν X e (Q n) z x) (Iic z) z ∧
      DifferentiableWithinAt ℝ (fun x => B1.appellCandidateValue P ν X e (Q n) z x) (Ici z) z ∧
      derivWithin (fun x => B1.appellCandidateValue P ν X e (Q n) z x) (Iic z) z =
        derivWithin (fun x => B1.appellCandidateValue P ν X e (Q n) z x) (Ici z) z -
        (Q n).derivative.eval z * atom ∧
      (B1.SmoothFitAt (fun x => B1.appellCandidateValue P ν X e (Q n) z x) z ↔
        (Q n).derivative.eval z * atom = 0) at hFit
  rw [← hv] at hFit
  refine ⟨hConv,hCont.continuousAt,hFit.1,hFit.2.1,hFit.2.2.1,hFit.2.2.2,?_⟩
  intro hNonzero
  have htail := (hExp.resolve_left (fun h => hq.ne' h.1)).2
  have hBdd : ∀ᵐ w ∂P, ∀ t : ℝ≥0, BddAbove ((fun s => X s w) '' Iic t) := by
    filter_upwards [hX.1.cadlag_ae] with w hw t
    convert Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun r => X r w) hw t using 1
    ext b
    constructor
    · rintro ⟨r,hr,rfl⟩; exact ⟨r,hr,rfl⟩
    · rintro ⟨r,hr,rfl⟩; exact ⟨r,hr,rfl⟩
  have hzero := AppellLane.noAtomOfExpSupIffRegularAbove P ν X e q hq
    (Eventually.of_forall fun w => by simp [hX.1.start_zero])
    hBdd (outerExpTopNull ν q hq e htail) htail Y (fun _ => rfl) hY
  rw [hFit.2.2.2, mul_eq_zero, or_iff_right hNonzero]
  exact ((ENNReal.toReal_eq_zero_iff _).trans (or_iff_left (measure_ne_top μ _))).trans hzero
