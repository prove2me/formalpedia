-- Prove2me | solution 1 for Mata2024.Bridges.singleBarrierStoppedCashMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:35.989358+00:00
-- url     : https://prove2.me/submissions/806c0eb1-3723-4b88-a09a-99cd306aa5b7

import Theorems.hex_e9.hex_f6.Thm_Mata2024_Bridges_singleBarrierCanonicalCash
import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Theorems.hex_a9.hex_92.Thm_Mata2024_Bridges_stoppedDiscountAverage
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x q r : ℝ) (hb : Eligible M b) (hr : 0 < r)
    (L R : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞) (hmL : Measurable L) (hmR : Measurable R)
    (h : ∀ (u : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else u+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b then Lst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max u 0
        let r (s : ℝ≥0) := if 0 < b then Rst y b (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-u) 0
        L (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure l) ∧
        R (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure r)) :
    let Tlaw := (expMeasure r).map Real.toNNReal
    let Dlaw := P.map (fun ω t => M.X t ω)
    (∫⁻ (p : ℝ≥0×(ℝ≥0→ℝ)),L (p.1,x,p.2) ∂Tlaw.prod Dlaw) = dividendNPV P (q+r) (barrier M b x) ∧
    (∫⁻ (p : ℝ≥0×(ℝ≥0→ℝ)),R (p.1,x,p.2) ∂Tlaw.prod Dlaw) = injectionNPV P (q+r) (barrier M b x) := by
  dsimp only
  let μ := expMeasure r
  let Tlaw := μ.map Real.toNNReal
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  let Dlaw := P.map X
  let π := barrier M b x
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure Tlaw := Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  letI : IsProbabilityMeasure Dlaw := Measure.isProbabilityMeasure_map hmX.aemeasurable
  obtain ⟨hTail,hpos⟩ := Mata2024.Bridges.exponentialRealSurvival r hr
  have doMean (G : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞) (hmG : Measurable G) (A : ℝ≥0 → Ω → ℝ)
      (hPath : ∀ᵐ ω ∂P, ∃ U : StieltjesFunction ℝ, (∀ t < 0,U t = 0) ∧
        (∀ t : ℝ≥0,U t = A t ω) ∧
        ∀ T > (0:ℝ≥0), G (T,x,X ω) =
          ∫⁻ s in Ico (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure (fun t => A t ω)) :
      (∫⁻ (p : ℝ≥0×(ℝ≥0→ℝ)), G (p.1,x,p.2) ∂Tlaw.prod Dlaw) =
        ∫⁻ ω,discountedIntegral (q+r) (fun t => A t ω) ∂P := by
    let g (p : ℝ≥0×(ℝ≥0→ℝ)) := G (p.1,x,p.2)
    have hmg : Measurable g := hmG.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    change (∫⁻ p,g p ∂Tlaw.prod Dlaw) = _
    have hm : Measurable (fun Y : ℝ≥0→ℝ => ∫⁻ t,g (t,Y) ∂Tlaw) :=
      (hmg.comp measurable_swap).lintegral_prod_right'
    rw [lintegral_prod _ hmg.aemeasurable,lintegral_lintegral_swap (f:=fun a w => g (a,w)) hmg.aemeasurable,
      lintegral_map hm hmX]
    apply lintegral_congr_ae
    filter_upwards [hPath] with ω ho
    obtain ⟨U,hU0,hU,hG⟩ := ho
    have hg : Measurable (fun t : ℝ≥0 => g (t,X ω)) := hmg.comp (measurable_id.prodMk measurable_const)
    change (∫⁻ t,g (t,X ω) ∂Tlaw) = _
    rw [lintegral_map hg measurable_real_toNNReal]
    have hpath (dummy : Unit) : pathMeasure (fun t => A t ω) = U.measure := by
      have hh : (fun t => A t ω) = fun t : ℝ≥0 => U t := funext (fun t => (hU t).symm)
      exact (congrArg pathMeasure hh).trans (Noba2021.Bridges.atomStieltjesBridge U hU0).1
    have hposU : ∀ᵐ s ∂U.measure, 0 ≤ s :=
      (measure_eq_zero_iff_ae_notMem.mp (Noba2021.Bridges.atomStieltjesBridge U hU0).2).mono
        (fun s hs => le_of_not_gt hs)
    have hEq : (∫⁻ t,g (t.toNNReal,X ω) ∂μ) =
        ∫⁻ t,(∫⁻ s in Ico (0:ℝ) t,ENNReal.ofReal (Real.exp (-q*s)) ∂U.measure) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with t ht
      have hp : (0:ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
      have H := hG t.toNNReal hp
      rwa [Real.coe_toNNReal _ ht.le,hpath ()] at H
    change (∫⁻ t,g (t.toNNReal,X ω) ∂μ) = ∫⁻ t, ENNReal.ofReal (Real.exp (-(q+r)*t)) ∂pathMeasure (fun t => A t ω)
    rw [hpath (),hEq]
    exact Mata2024.Bridges.stoppedDiscountAverage μ U.measure hposU q r hTail
  refine ⟨doMean L hmL π.L ?_,doMean R hmR π.R ?_⟩
  · filter_upwards [Mata2024.Bridges.singleBarrierCanonicalCash P F M b x hb] with ω hC
    obtain ⟨h0,hCd,hB,U,V,hU0,_,hUV,hL,_⟩ := hC
    refine ⟨U,hU0,fun t => ?_,fun T hT => ?_⟩
    · exact (hUV t).1.trans (congrFun hL t).symm
    · exact (h x (X ω) h0 hCd hB T hT).1.trans
        (congrArg (fun A => ∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure A) hL.symm)
  · filter_upwards [Mata2024.Bridges.singleBarrierCanonicalCash P F M b x hb] with ω hC
    obtain ⟨h0,hCd,hB,U,V,_,hV0,hUV,_,hR⟩ := hC
    refine ⟨V,hV0,fun t => ?_,fun T hT => ?_⟩
    · exact (hUV t).2.trans (congrFun hR t).symm
    · exact (h x (X ω) h0 hCd hB T hT).2.trans
        (congrArg (fun A => ∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure A) hR.symm)
