-- Prove2me | solution 1 for Noba2021.lemma5_6
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:18:03.67283+00:00
-- url     : https://prove2.me/submissions/ea927d22-eb09-4d06-90f9-95a6579bddaf

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_2e.hex_1c.Thm_Noba2021_Bridges_candidateFullDensityProfile
import Theorems.hex_45.hex_b5.Thm_Noba2021_Bridges_clineOneFromBoundedDensity
import Theorems.hex_49.hex_89.Thm_Noba2021_Bridges_boundedAntitonePrimitiveShape
import Theorems.hex_f1.hex_a3.Thm_Noba2021_Bridges_upperReflectedDiscountOrder
import Theorems.hex_6e.hex_b0.Thm_Noba2021_Bridges_upperReflectedExpectedDiscountDrop
import Theorems.hex_77.hex_21.Thm_Noba2021_Bridges_clampedDropLocalLipschitz
import Theorems.hex_82.hex_ce.Thm_Noba2021_Bridges_clineTwoFromLocalDensity
import Theorems.hex_56.hex_54.Thm_Noba2021_Bridges_derivativeOnConstantRight
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
    ∃ d e : ℝ → ℝ, Cline1 (v M q β (candidate M q β)) d ∧
      (¬ BV M → Cline2 (v M q β (candidate M q β)) d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) ∧
      (∀ x ≥ candidate M q β, d x = 1 ∧ e x = 0) := by
  let a := candidate M q β
  let f := v M q β a
  obtain ⟨d,hF,hM',hB,hA,hP,hRep⟩ := Noba2021.Bridges.candidateFullDensityProfile P F M hM q hq hreg β hβ
  have hS := (Noba2021.Bridges.boundedAntitonePrimitiveShape f d β hM' hB hP).1
  have h1 := Noba2021.Bridges.clineOneFromBoundedDensity f d β (zero_lt_one.trans hβ) hF hS hM' hB hP
  refine ⟨d,deriv d,h1,?_,fun x _ => hB x,
    fun x hx => ⟨hA x hx,Noba2021.Bridges.derivativeOnConstantRight d a 1 hA x hx⟩⟩
  intro hUBV
  have ha : 0 < a :=
    (Noba2021.candidate_properties P F M hM q hq hreg β hβ).2.2.2.2.2.2.2.2 hUBV |>.1
  let R (x : ℝ) := ∫ ω, disc q (firstBelow (upper M a x) 0 ω) ∂P
  let b := a+1
  have hab : a < b := by linarith
  obtain ⟨_,e,_,he,_⟩ := hreg hUBV b (ha.trans hab)
  have hR : Antitone R := (Noba2021.Bridges.upperReflectedDiscountOrder M q a hq).2.1 0
  have hDrop (x : ℝ) (hx : x ∈ Icc 0 a) (y : ℝ) (_hy : y ∈ Icc 0 a) (hxy : x ≤ y) :
      R x-R y ≤ phiDown M q b x-phiDown M q b y :=
    Noba2021.Bridges.upperReflectedExpectedDiscountDrop M q a b x y hq ha hab.le hx hxy
  have hLd := Noba2021.Bridges.clampedDropLocalLipschitz R (phiDown M q b) e a b β
    ha hab (zero_lt_one.trans hβ).le hR he hDrop
  have hLoc : LocallyLipschitzOn (Ioi 0) d := by
    intro x hx
    obtain ⟨K,U,hU,hKU⟩ := hLd hx
    refine ⟨K,U ∩ Ioi 0,inter_mem hU self_mem_nhdsWithin,?_⟩
    intro y hy z hz
    rw [hRep hUBV y hy.2,hRep hUBV z hz.2]
    exact hKU hy.1 hz.1
  exact Noba2021.Bridges.clineTwoFromLocalDensity f d h1 hLoc
    (fun x y => (hM'.antitoneOn _).intervalIntegrable) hP
