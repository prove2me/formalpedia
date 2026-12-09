-- Prove2me | solution 1 for Noba2021.Bridges.candidateAntitoneInteriorDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:11:14.335219+00:00
-- url     : https://prove2.me/submissions/98955293-00a9-4357-9ffa-99b6208ab6a9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_ee.hex_40.Thm_Noba2021_Bridges_weakReflectedExitIdentity
import Theorems.hex_60.hex_b5.Thm_Noba2021_Bridges_drawdownDiscountRightLevelContinuous
import Theorems.hex_ea.hex_47.Thm_Noba2021_Bridges_thresholdDiscountMixture
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q)
    (β : ℝ) (hβ : 1 < β) (ha : 0 < candidate M q β) :
    let a := candidate M q β
    ∃ d : ℝ → ℝ, Antitone d ∧ d a = 1 ∧
      (∀ x ≤ a, d x ∈ Icc 1 β) ∧
      (∀ x ∈ Ioo 0 a, ContinuousWithinAt (phiUp M q a) (Icc 0 a) x →
        ContinuousWithinAt (phiDown M q a) (Icc 0 a) x →
        d x = phiUp M q a x + β*phiDown M q a x) := by
  dsimp only
  let a := candidate M q β
  have ha' : 0 < a := ha
  have hβ0 := zero_lt_one.trans hβ
  obtain ⟨_,_,_,_,hlo,hhi,_,_,_⟩ :=
    Noba2021.candidate_properties P F M hM q hq hreg β hβ
  obtain ⟨S,W,hS,hW,h01,hSa,hWa,hid⟩ := Noba2021.Bridges.weakReflectedExitIdentity M q a hq ha'
  have hright : β*nu M q a ≤ 1 := by
    have H : ContinuousWithinAt (fun x => β*nu M q x) (Ioi a) a :=
      (Noba2021.Bridges.drawdownDiscountRightLevelContinuous M q hq a).const_mul β
    have hc : a ∈ closure (Ioi a) := by
      rw [closure_Ioi]
      exact mem_Ici.mpr le_rfl
    have H₀ : ContinuousWithinAt (fun _ : ℝ => (1:ℝ)) (Ioi a) a := continuousWithinAt_const
    exact H.closure_le hc H₀ (fun x hx => hhi x hx)
  have hs : S a ≤ 1/β := by
    rw [hSa]
    exact (le_div_iff₀ hβ0).mpr (by linarith)
  have hw : 1/β ≤ W a := hWa _ (fun b hb => (div_le_iff₀ hβ0).mpr
    (by linarith [hlo b hb.1 hb.2]))
  obtain ⟨p,hp,hm,he,hr⟩ :=
    Noba2021.Bridges.thresholdDiscountMixture S W a β hβ0
      (fun _ _ h => hS h) (fun _ _ h => hW h) (fun x => (h01 x).1) (fun x => (h01 x).2) hs hw
  dsimp only at hm he hr
  refine ⟨fun x => β*((1-p)*S x + p*W x),hm,he,hr,?_⟩
  intro x hx hU hD
  obtain ⟨hu,hd⟩ := hid x hx hU hD
  change β*((1-p)*S x + p*W x) = phiUp M q a x + β*phiDown M q a x
  rw [hu,hd]
  calc
    _ = β*phiDown M q a x + phiUp M q a x*(β*((1-p)*S a+p*W a)) := by ring
    _ = _ := by rw [he]; ring
