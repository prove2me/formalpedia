-- Prove2me | solution 1 for Mata2024.Bridges.mixedGUpperCostShape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:47:17.962219+00:00
-- url     : https://prove2.me/submissions/c11ecc0f-8c9d-4a14-972c-3f8280b43fd9

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_9e.hex_c0.Thm_Mata2024_Bridges_mixedCostPayoffData
import Theorems.hex_14.hex_92.Thm_Mata2024_Bridges_mixedCostNonnegative
import Theorems.hex_43.hex_a8.Thm_Mata2024_Bridges_mixedGExterior
import Theorems.hex_33.hex_87.Thm_Mata2024_Bridges_upperInteriorOccupationOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α b r β p : ℝ) (hα : 0 < α) (hr : 0 < r) (hβ : 1 < β) (hb : 0 < b)
    (w : ℝ→ℝ) (hw : Payoff w α r β) (hp : p∈Icc 0 1)
    (hTop : mixedG M α r β b p w b=1) :
    let d (x : ℝ) := if x≤0 then β else mixedG M α r β b p w x
    Antitone d ∧ ∀ x, 1 ≤ d x ∧ d x ≤ β := by
  dsimp only
  let G := mixedG M α r β b p w
  let d (x : ℝ) := if x≤0 then β else G x
  let f (z : ℝ) := β*α-r*mixedSlope w p z
  have hn := Mata2024.Bridges.mixedCostNonnegative α r β hr w hw p hp
  obtain ⟨hm,_,hB⟩ := Mata2024.Bridges.mixedCostPayoffData α r β hr w hw p hp
  have hC : 0 ≤ β*α := mul_nonneg (by linarith) hα.le
  have hI (x y : ℝ) (hx : x∈Ioc 0 b) (hy : y∈Ioc 0 b) (hxy : x≤y) :
      G y ≤ G x ∧ G x ≤ β := by
    have H (weak : Bool) := Mata2024.Bridges.upperInteriorOccupationOrder M hM b α (β*α) x y
      hb hα hC hx hy hxy f hm hn hB weak
    have H0 := H false
    have H1 := H true
    dsimp only [Bool.false_eq_true,if_false] at H0
    dsimp only [if_true] at H1
    constructor
    · dsimp [G,mixedG,f] 
      exact sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_left H0.2 (sub_nonneg.mpr hp.2))
        (mul_le_mul_of_nonneg_left H1.2 hp.1)) β
    · dsimp [G,mixedG,f]
      have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) H0.1) (mul_nonneg hp.1 H1.1)
      exact sub_le_self β h
  have hE (x : ℝ) (hx : b ≤ x) : G x=1 :=
    ((Mata2024.Bridges.mixedGExterior M b α r β p hb.le w).2 x hx).trans hTop
  have hB (x : ℝ) : 1 ≤ d x ∧ d x ≤ β := by
    by_cases hx : x≤0
    · simp only [d,if_pos hx]
      exact ⟨hβ.le,le_rfl⟩
    rw [show d x=G x from if_neg hx]
    by_cases hl : x≤b
    · have h := hI x b ⟨lt_of_not_ge hx,hl⟩ ⟨hb,le_rfl⟩ hl
      exact ⟨hTop ▸ h.1,h.2⟩
    · rw [hE x (le_of_not_ge hl)]
      exact ⟨le_rfl,hβ.le⟩
  refine ⟨?_,hB⟩
  intro x y hxy
  by_cases hx : x≤0
  · simpa only [d,if_pos hx] using (hB y).2
  have hy : ¬ y≤0 := fun hy => hx (hxy.trans hy)
  change d y ≤ d x
  simp only [d,if_neg hx,if_neg hy]
  by_cases hyb : y≤b
  · exact (hI x y ⟨lt_of_not_ge hx,hxy.trans hyb⟩ ⟨lt_of_not_ge hy,hyb⟩ hxy).1
  · rw [hE y (le_of_not_ge hyb)]
    simpa only [d,if_neg hx] using (hB x).1
