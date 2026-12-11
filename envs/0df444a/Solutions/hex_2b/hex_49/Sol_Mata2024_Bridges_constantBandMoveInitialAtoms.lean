-- Prove2me | solution 1 for Mata2024.Bridges.constantBandMoveInitialAtoms
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:10:51.948204+00:00
-- url     : https://prove2.me/submissions/729d8671-74b6-4b24-8ea4-d5c2cc99b873

import Theorems.hex_7d.hex_cc.Thm_Mata2024_Bridges_stieltjesStepAtZero
import Theorems.hex_6d.hex_50.Thm_Mata2024_Bridges_variableUpperStieltjesPairUnique
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ → ℝ) (a c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c = 0 ∨ d = 0) (hZ : ∀ t, Z t = Y t+(if t < 0 then 0 else c)-(if t < 0 then 0 else d))
    (L R U V : StieltjesFunction ℝ)
    (hL0 : ∀ t < 0, L t = 0) (hR0 : ∀ t < 0, R t = 0)
    (hU0 : ∀ t < 0, U t = 0) (hV0 : ∀ t < 0, V t = 0)
    (h1 : ∀ t, Y t-L t+R t ∈ Icc 0 a) (h2 : ∀ t, Z t-U t+V t ∈ Icc 0 a)
    (hLc : L.measure {t | Y t-L t+R t < a} = 0)
    (hRc : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hUc : U.measure {t | Z t-U t+V t < a} = 0)
    (hVc : V.measure {t | 0 < Z t-U t+V t} = 0)
    (hS : L.measure ⟂ₘ R.measure) (hS' : U.measure ⟂ₘ V.measure)
    (hcb : 0 < c → Y 0-L 0+R 0 = a ∧ R.measure {0} = 0)
    (hdb : 0 < d → Y 0-L 0+R 0 = 0 ∧ L.measure {0} = 0) :
    ∀ t ≥ 0,U t = L t+c ∧ V t = R t+d := by
  obtain ⟨C,hC,hCm⟩ := Mata2024.Bridges.stieltjesStepAtZero c hc
  obtain ⟨D,hD,hDm⟩ := Mata2024.Bridges.stieltjesStepAtZero d hd
  let A := L+C
  let B := R+D
  have he (t : ℝ) : Z t-A t+B t = Y t-L t+R t := by
    change Z t-(L t+C t)+(R t+D t) = _
    rw [hZ,hC,hD]
    ring
  have hA₀ (t : ℝ) (ht : t < 0) : A t = 0 := by
    change L t+C t = 0
    rw [hL0 t ht,hC,if_pos ht,add_zero]
  have hB₀ (t : ℝ) (ht : t < 0) : B t = 0 := by
    change R t+D t = 0
    rw [hR0 t ht,hD,if_pos ht,add_zero]
  have hA : A.measure {t | Z t-A t+B t < a} = 0 := by
    simp_rw [he]
    change (L+C).measure _ = _
    rw [StieltjesFunction.measure_add,Measure.add_apply,hLc,zero_add,hCm,Measure.smul_apply,smul_eq_mul]
    by_cases h : c = 0
    · simp [h]
    · have hnot : (0:ℝ) ∉ {t | Y t - L t + R t < a} := by
        change ¬ Y 0-L 0+R 0 < a
        simp [(hcb (lt_of_le_of_ne hc (fun hh => h hh.symm))).1]
      rw [Measure.dirac_apply,Set.indicator_of_notMem hnot,mul_zero]
  have hB : B.measure {t | 0 < Z t-A t+B t} = 0 := by
    simp_rw [he]
    change (R+D).measure _ = _
    rw [StieltjesFunction.measure_add,Measure.add_apply,hRc,zero_add,hDm,Measure.smul_apply,smul_eq_mul]
    by_cases h : d = 0
    · simp [h]
    · have hnot : (0:ℝ) ∉ {t | 0 < Y t - L t + R t} := by
        change ¬ 0 < Y 0-L 0+R 0
        simp [(hdb (lt_of_le_of_ne hd (fun hh => h hh.symm))).1]
      rw [Measure.dirac_apply,Set.indicator_of_notMem hnot,mul_zero]
  have hAtom (μ : Measure ℝ) (e : ℝ) (hμ : μ {0} = 0) :
      (ENNReal.ofReal e • Measure.dirac (0:ℝ)) ⟂ₘ μ := by
    refine ⟨({0}:Set ℝ)ᶜ,measurableSet_singleton _ |>.compl,?_,by simpa only [compl_compl] using hμ⟩
    simp
  have hs : A.measure ⟂ₘ B.measure := by
    change (L+C).measure ⟂ₘ (R+D).measure
    rw [StieltjesFunction.measure_add,StieltjesFunction.measure_add,hCm,hDm]
    rcases hcd with h | h
    · simp only [h,ENNReal.ofReal_zero,zero_smul,add_zero]
      by_cases h₂ : d = 0
      · simpa only [h₂,ENNReal.ofReal_zero,zero_smul,add_zero] using hS
      · exact (hS.symm.add_left (hAtom L.measure d (hdb (lt_of_le_of_ne hd (fun hh => h₂ hh.symm))).2)).symm
    · simp only [h,ENNReal.ofReal_zero,zero_smul,add_zero]
      by_cases h₂ : c = 0
      · simpa only [h₂,ENNReal.ofReal_zero,zero_smul,add_zero] using hS
      · exact hS.add_left (hAtom R.measure c (hcb (lt_of_le_of_ne hc (fun hh => h₂ hh.symm))).2)
  obtain ⟨hU,hV⟩ :=
    Mata2024.Bridges.variableUpperStieltjesPairUnique Z (fun _ => a) U V A B
      hU0 hV0 hA₀ hB₀ h2 (fun t => he t ▸ h1 t) hUc hVc hA hB hS' hs
  intro t ht
  rw [hU,hV]
  change L t+C t = L t+c ∧ R t+D t = R t+d
  simp only [hC,hD,not_lt.mpr ht,if_false,and_self]
