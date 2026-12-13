-- Prove2me | solution 1 for RefractedLevy2010.Bridges.theorem4UBVUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:09:29.724525+00:00
-- url     : https://prove2.me/submissions/df7ef841-9404-412c-97b8-0399e4ae5ab6

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_fb.hex_c1.Thm_RefractedLevy2010_Bridges_theorem4UBVUpperPositive
import Theorems.hex_0d.hex_4e.Thm_RefractedLevy2010_Bridges_upperExitAtThreshold
import Theorems.hex_1d.hex_da.Thm_RefractedLevy2010_Bridges_refractedScaleDiscountTerms
import Theorems.hex_1c.hex_75.Thm_RefractedLevy2010_Bridges_exitValueDiscountLimit
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a) (hUBV : ¬ X.BoundedVariation) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0 / w W V δ b a 0 := by
  classical
  letI := X.isProbability
  by_cases H : b = a
  · subst b
    exact Bridges.upperExitAtThreshold X δ q a x hδ hq ha hx hxa W V hW hV U hU
  have hbb := lt_of_le_of_ne hba H
  have Hpos (s : ℝ) (hs : 0 < s) (F G : ℝ → ℝ)
      (hF : IsScaleFunction X s F) (hG : IsScale (fun θ => X.ψ θ-δ*θ) s G) :
      exitValue P s (upper U a) {ω | upper U a ω < lower U 0 ω} =
        w F G δ b x 0 / w F G δ b a 0 :=
    Bridges.theorem4UBVUpperPositive X hcomplete δ hδ b x U hU s hs F G hF hG a ha hx hxa hb hbb hUBV
  by_cases hq0 : 0 < q
  · exact Hpos q hq0 W V hW hV
  have he : q = 0 := le_antisymm (le_of_not_gt hq0) hq
  subst q
  let qn (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hpn0 (n : ℕ) : 0 < qn n := by dsimp only [qn]; positivity
  have hqn (n : ℕ) : 0 ≤ qn n ∧ qn n ≤ 1 :=
    ⟨(hpn0 n).le,(div_le_one (by positivity : 0 < (n : ℝ)+1)).2
      (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hLim : Tendsto qn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Wn Vn pn rn hWn hVn hpn hrn hRoots using
    (fun n => RefractedLevy2010.scalePair X δ hδ (qn n) (hqn n).1)
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => hUBV H.1
  have hWmon := (Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1).2.1
  have hVnon := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2
  have hWa := Bridges.scalePositiveOnInterior X hXno 0 le_rfl W hW a ha
  have hwa : 0 < w W V δ b a 0 := by
    have hI : 0 ≤ ∫ y in b..a,V (a-y)*deriv W y :=
      intervalIntegral.integral_nonneg hba (fun _ _ => mul_nonneg (hVnon _) hWmon.deriv_nonneg)
    simpa only [w,sub_zero] using hWa.trans_le (le_add_of_nonneg_right (mul_nonneg hδ.1.le hI))
  have hw (t : ℝ) (ht : 0 ≤ t) :=
    (Bridges.refractedScaleDiscountTerms X δ b t 1 hδ hb ht zero_le_one
      qn hqn hLim W V hW hV Wn Vn hWn hVn).2.1
  let T := upper U a
  let S := lower U 0
  have hTs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
  have hSs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  have hTm : Measurable T := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hSm : Measurable S := hSs.measurable.mono hSs.measurableSpace_le le_rfl
  let A : Set Ω := {ω | T ω < S ω}
  have hA : MeasurableSet A := measurableSet_lt hTm hSm
  let T' (ω : Ω) := if ω ∈ A then T ω else ⊤
  have hT' : Measurable T' := hTm.ite hA measurable_const
  have hRestrict (s : ℝ) : exitValue P s T' univ = exitValue P s T A := by
    unfold exitValue
    congr 1
    funext ω
    by_cases hω : ω ∈ A <;> simp [T',hω]
  have hE := Bridges.exitValueDiscountLimit P T' hT' 0 qn (fun n => (hqn n).1) hLim
  simp_rw [hRestrict] at hE
  exact tendsto_nhds_unique hE (((hw x hx).div (hw a ha.le) hwa.ne').congr
    fun n => (Hpos _ (hpn0 n) _ _ (hWn n) (hVn n)).symm)
