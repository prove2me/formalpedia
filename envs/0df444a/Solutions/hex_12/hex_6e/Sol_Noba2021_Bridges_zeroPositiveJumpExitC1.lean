-- Prove2me | solution 1 for Noba2021.Bridges.zeroPositiveJumpExitC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:19:44.085885+00:00
-- url     : https://prove2.me/submissions/b4307395-9981-4fd4-bd5a-1550ac363e6a

import Theorems.hex_ba.hex_2c.Thm_Noba2021_Bridges_actualTripletTargetedAdapterWithChapterEight
import Theorems.hex_f7.hex_ce.Thm_Noba2021_Bridges_completedCoreWithUsualRiskWithChapterEight
import Theorems.hex_6e.hex_7e.Thm_Noba2021_Bridges_finitePositiveCoreIsUnboundedVariation
import Theorems.hex_55.hex_33.Thm_Noba2021_Bridges_negativeCoreScaleResolventBundle
import Theorems.hex_a5.hex_94.Thm_Noba2021_Bridges_classicalCoreHeadExitsC1
import Theorems.hex_3b.hex_fe.Thm_Noba2021_Bridges_classicalCoreHeadFromOriginalPaths
import Theorems.hex_d3.hex_b6.Thm_Noba2021_Bridges_rawCoreExitClockCharts
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hV : ¬ BV M)
    (hzero : M.ν (Ioi 0)=0) :
    ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) := by
  obtain ⟨hν,hChar⟩ := Noba2021.Bridges.actualTripletTargetedAdapterWithChapterEight M
  let S : LevyKhintchineTriple := ⟨M.γ,M.σ2,M.ν,hν⟩
  have hRestr : M.ν=M.ν.restrict (Iio (0:ℝ)) := by
    have H : M.ν (Ici (0:ℝ))=0 := by
      rw [← show ({0}:Set ℝ) ∪ Ioi 0=Ici 0 by ext t; simp [le_iff_eq_or_lt,eq_comm],
        measure_union (by simp : Disjoint ({0}:Set ℝ) (Ioi 0)) measurableSet_Ioi,
        hν.1,hzero,zero_add]
    have hh : ∀ᵐ t ∂M.ν, t∈Iio (0:ℝ) := ae_iff.mpr (by
      change M.ν (Iio (0:ℝ))ᶜ=0
      rw [compl_Iio]
      exact H)
    exact (Measure.restrict_eq_self_of_ae_mem hh).symm
  obtain ⟨hNeg,hVar⟩ := Noba2021.Bridges.finitePositiveCoreIsUnboundedVariation M hV
    (by rw [hzero]; exact ENNReal.zero_lt_top) S hRestr rfl
  have hXm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  obtain ⟨FN,N,hN,_,_,_,hBV,hRisk,hReg⟩ :=
    Noba2021.Bridges.completedCoreWithUsualRiskWithChapterEight P M.X M.levy hXm S hNeg hVar hChar
  letI : IsProbabilityMeasure P.completion := ⟨by change P univ=1; exact measure_univ⟩
  obtain ⟨W,hW,_,hWc,hWd,hWP,hW₀,hRes⟩ :=
    Noba2021.Bridges.negativeCoreScaleResolventBundle N hReg hRisk hBV q hq
  obtain ⟨V,hV,_,_,_,_,_,_⟩ :=
    Noba2021.Bridges.negativeCoreScaleResolventBundle N hReg hRisk hBV (q+1) (add_pos hq zero_lt_one)
  obtain ⟨hUp,hDown⟩ := Noba2021.Bridges.classicalCoreHeadExitsC1 N hRisk q 1 a hq zero_lt_one ha W V
    hW hV hWP hW₀ hWd hWc (fun x hx => hRes a x ha hx.1.le hx.2.le)
  let Y (w : Ω) (t : ℝ≥0) := M.X t w
  have hym : Measurable Y := measurable_pi_lambda _ hXm
  have he (x : ℝ) (i : Bool) :
      (if i then phiUp M q a x else phiDown M q a x) =
        ∫ w, if i then (if firstAbove (shifted N.X x) a w < firstBelow (shifted N.X x) 0 w then
          disc q (firstAbove (shifted N.X x) a w) else 0)
          else (if firstBelow (shifted N.X x) 0 w < firstAbove (shifted N.X x) a w then
          disc q (firstBelow (shifted N.X x) 0 w) else 0) ∂P.completion := by
    obtain ⟨U,D,hU,hD,hUD⟩ := Noba2021.Bridges.rawCoreExitClockCharts a x
    have hE : ∀ᵐ w ∂P, U (Y w)=firstAbove (fun t (_ : Unit) => x+Y w t) a () ∧
        D (Y w)=firstBelow (fun t (_ : Unit) => x+Y w t) 0 () :=
      M.levy.cadlag_ae.mono (fun w h => hUD (Y w) (fun t => (h t).1))
    have h := Noba2021.Bridges.classicalCoreHeadFromOriginalPaths P Y FN N hN a q x hq
      (U ∘ Y) (D ∘ Y) hE (hU.comp hym) (hD.comp hym) i
    refine Eq.trans ?_ h
    cases i <;> simp only [Bool.false_eq_true,if_false,if_true,phiUp,phiDown] <;> apply integral_congr_ae <;>
      filter_upwards [hE] with w hw <;> simp [Function.comp_def,hw.1,hw.2,firstAbove,firstBelow,Y] <;> congr 5 <;> apply Subsingleton.elim
  refine ⟨hUp.congr (fun x hx => ?_),hDown.congr (fun x hx => ?_)⟩
  · simpa only [if_true] using (he x true)
  · simpa only [Bool.false_eq_true,if_false] using (he x false)
