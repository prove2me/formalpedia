-- Prove2me | solution 1 for RefractedLevy2010.Bridges.theorem4Lower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:53:41.133353+00:00
-- url     : https://prove2.me/submissions/06863393-2ee9-4321-a5ef-3d836480e288

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f7.hex_53.Thm_RefractedLevy2010_Bridges_bvTwoSidedUpperExit
import Theorems.hex_1c.hex_a8.Thm_RefractedLevy2010_Bridges_theorem4UBVUpper
import Theorems.hex_89.hex_aa.Thm_RefractedLevy2010_Bridges_integratedBandDensity
import Theorems.hex_7a.hex_b8.Thm_RefractedLevy2010_Bridges_exitBudgetUsingDensity
import Theorems.hex_fe.hex_3b.Thm_RefractedLevy2010_Bridges_exitValueMinSplit
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_1d.hex_da.Thm_RefractedLevy2010_Bridges_refractedScaleDiscountTerms
import Theorems.hex_1c.hex_75.Thm_RefractedLevy2010_Bridges_exitValueDiscountLimit
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_1d.hex_c2.Thm_RefractedLevy2010_theorem6_band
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
    (hb : 0 ≤ b) (hba : b ≤ a) :
    exitValue P q (lower U 0) {ω | lower U 0 ω < upper U a ω} =
      z W V q δ b x - z W V q δ b a / w W V δ b a 0 * w W V δ b x 0 := by
  classical
  letI := X.isProbability
  let S := lower U 0
  let T := upper U a
  have hTs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
  have hSs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  have hTm : Measurable T := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hSm : Measurable S := hSs.measurable.mono hSs.measurableSpace_le le_rfl
  have htie : ∀ᵐ ω ∂P, S ω = T ω → T ω = ⊤ := by
    filter_upwards [hU.2.2] with ω hUω
    have h0 : U 0 ω = x := by simpa [X.X_zero ω] using hUω 0
    exact Bridges.distinctPassageNoFiniteTie U ω (hU.2.1.2.1 ω) a 0
      (h0.symm ▸ hx) (h0.symm ▸ hxa) ha
  have positive (s : ℝ) (hs : 0 < s) (F G : ℝ → ℝ)
      (hF : IsScaleFunction X s F) (hG : IsScale (fun θ => X.ψ θ - δ*θ) s G) :
      exitValue P s S {ω | S ω < T ω} =
        z F G s δ b x - z F G s δ b a / w F G δ b a 0 * w F G δ b x 0 := by
    have hup : exitValue P s T {ω | T ω < S ω} = w F G δ b x 0 / w F G δ b a 0 := by
      by_cases hBV : X.BoundedVariation
      · exact Bridges.bvTwoSidedUpperExit X hcomplete δ b s a x hδ hBV hs.le ha hx hxa hb hba F G hF hG U hU
      · exact Bridges.theorem4UBVUpper X hcomplete δ hδ b x U hU s hs.le F G hF hG a ha hx hxa hb hba hBV
    obtain ⟨hi,hm⟩ := Bridges.integratedBandDensity X δ b s a x hδ hs.le hx hxa hb hba F G hF hG
    have hd := RefractedLevy2010.theorem6_band X hcomplete δ hδ b x U hU s hs.le F G hF hG a ha hx hxa hb hba
    have he := Bridges.exitBudgetUsingDensity P U s hs (fun ω => min (S ω) (T ω))
      (hSm.min hTm) _ hd hi
    rw [Bridges.exitValueMinSplit P s hs.le S T hSm hTm htie,hup,hm] at he
    have hh : z F G s δ b a / w F G δ b a 0 * w F G δ b x 0 =
        w F G δ b x 0 / w F G δ b a 0 * z F G s δ b a := by
      simp only [div_eq_mul_inv]; ring
    rw [hh]
    linarith only [he]
  by_cases hq0 : 0 < q
  · exact positive q hq0 W V hW hV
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
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hWmon := (Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1).2.1
  have hVnon := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2
  have hWa := Bridges.scalePositiveOnInterior X hXno 0 le_rfl W hW a ha
  have hwa : 0 < w W V δ b a 0 := by
    have hI : 0 ≤ ∫ y in b..a,V (a-y)*deriv W y :=
      intervalIntegral.integral_nonneg hba (fun _ _ => mul_nonneg (hVnon _) hWmon.deriv_nonneg)
    simpa only [w,sub_zero] using hWa.trans_le (le_add_of_nonneg_right (mul_nonneg hδ.1.le hI))
  obtain ⟨_,hwx,_,hzx⟩ := Bridges.refractedScaleDiscountTerms X δ b x 1 hδ hb hx zero_le_one
    qn hqn hLim W V hW hV Wn Vn hWn hVn
  obtain ⟨_,hwa',_,hza⟩ := Bridges.refractedScaleDiscountTerms X δ b a 1 hδ hb (hx.trans hxa) zero_le_one
    qn hqn hLim W V hW hV Wn Vn hWn hVn
  let A : Set Ω := {ω | S ω < T ω}
  have hA : MeasurableSet A := measurableSet_lt hSm hTm
  let S' (ω : Ω) := if ω ∈ A then S ω else ⊤
  have hS' : Measurable S' := hSm.ite hA measurable_const
  have hRestrict (s : ℝ) : exitValue P s S' univ = exitValue P s S A := by
    unfold exitValue
    congr 1
    funext ω
    by_cases hω : ω ∈ A <;> simp [S',hω]
  have hE := Bridges.exitValueDiscountLimit P S' hS' 0 qn (fun n => (hqn n).1) hLim
  simp_rw [hRestrict] at hE
  have hR := hzx.sub ((hza.div hwa' hwa.ne').mul hwx)
  have hZ (y : ℝ) : z W V 0 δ b y = 1 := by simp [z,Z]
  rw [hZ,hZ]
  exact tendsto_nhds_unique hE (hR.congr fun n => (positive _ (hpn0 n) _ _ (hWn n) (hVn n)).symm)
