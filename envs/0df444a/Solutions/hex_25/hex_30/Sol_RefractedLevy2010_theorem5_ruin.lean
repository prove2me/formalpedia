-- Prove2me | solution 1 for RefractedLevy2010.theorem5_ruin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:48:39.094671+00:00
-- url     : https://prove2.me/submissions/8d3c6136-2faa-4bee-b85c-18c25edfe56d

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_07.hex_97.Thm_RefractedLevy2010_Bridges_profitableShiftSmallRoot
import Theorems.hex_9d.hex_0f.Thm_RefractedLevy2010_Bridges_zeroScaleBoundFromMean
import Theorems.hex_1d.hex_da.Thm_RefractedLevy2010_Bridges_refractedScaleDiscountTerms
import Theorems.hex_34.hex_c3.Thm_RefractedLevy2010_Bridges_smallRootTailLimits
import Theorems.hex_1c.hex_75.Thm_RefractedLevy2010_Bridges_exitValueDiscountLimit
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_71.hex_c7.Thm_RefractedLevy2010_theorem5_down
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
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) 0 V)
    (hm : Integrable (X.X 1) P)
    (hprofit : δ < ∫ ω, X.X 1 ω ∂P) (hx : 0 ≤ x) (hb : 0 ≤ b) :
    exitValue P 0 (lower U 0) Set.univ =
      1 - ((∫ ω, X.X 1 ω ∂P) - δ) / (1 - δ * W b) * w W V δ b x 0 := by
  classical
  letI := X.isProbability
  let m := ∫ ω,X.X 1 ω ∂P
  let qn (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hq (n : ℕ) : 0 < qn n := by dsimp only [qn]; positivity
  have hqn (n : ℕ) : 0 ≤ qn n ∧ qn n ≤ 1 :=
    ⟨(hq n).le,(div_le_one (by positivity : 0 < (n : ℝ)+1)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hQ : Tendsto qn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Wn Vn pn rn hWn hVn hpn hrn hRoots using
    (fun n => RefractedLevy2010.scalePair X δ hδ (qn n) (hq n).le)
  obtain ⟨hr,hR,hQR,hMean,hΨ⟩ := Bridges.profitableShiftSmallRoot X δ hδ.1 hm hprofit qn rn hq hQ hrn
  obtain ⟨hWp,hw,_,hz⟩ := Bridges.refractedScaleDiscountTerms X δ b x 1 hδ hb hx zero_le_one
    qn hqn hQ W V hW hV Wn Vn hWn hVn
  have he (n : ℕ) : X.ψ (rn n)-qn n = δ*rn n := by
    have hh := (hrn n).1.2
    change X.ψ (rn n)-δ*rn n = qn n at hh
    linarith
  have hXN : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  obtain ⟨hTail,hDeriv⟩ := Bridges.smallRootTailLimits X hXN δ hδ.1 qn rn (fun n => (hq n).le) hr hR he
    W Wn hWn hWp b hb
  have hm0 : 0 < m := hδ.1.trans hprofit
  have hWb := Bridges.zeroScaleBoundFromMean X.ψ W m b hm0 hb hMean hΨ
    ⟨hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,fun θ hθ H => by simpa only [neg_mul] using hW.2.2.2.2 θ hθ H⟩
  have hDen : 0 < δ⁻¹-W b := sub_pos.mpr (hWb.trans_lt ((inv_lt_inv₀ hm0 hδ.1).2 hprofit))
  have hDen' : 0 < 1-δ*W b := by
    have hh := mul_pos hδ.1 hDen
    rw [mul_sub,mul_inv_cancel₀ hδ.1.ne'] at hh
    exact hh
  have hA : Tendsto (fun n => qn n*tailLaplace (Wn n) (rn n) b) atTop (𝓝 ((m-δ)*δ⁻¹)) := by
    refine (hQR.mul hTail).congr (fun n => ?_)
    field_simp [(hr n).ne']
  have hB := hA.div hDeriv hDen.ne'
  have hScale : (m-δ)*δ⁻¹/(δ⁻¹-W b) = (m-δ)/(1-δ*W b) := by
    field_simp [hδ.1.ne',hDen.ne',hDen'.ne']
  rw [hScale] at hB
  have hE := hz.sub (hB.mul hw)
  have hTs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2
  have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hExit := Bridges.exitValueDiscountLimit P (lower U 0) hTm 0 qn (fun n => (hq n).le) hQ
  have hB' (n : ℕ) := RefractedLevy2010.theorem5_down X hcomplete δ hδ b x U hU
    (qn n) (hq n) (Wn n) (Vn n) (hWn n) (hVn n) (rn n) (hrn n) hx hb
  exact tendsto_nhds_unique hExit (hE.congr (fun n => (hB' n).symm))
