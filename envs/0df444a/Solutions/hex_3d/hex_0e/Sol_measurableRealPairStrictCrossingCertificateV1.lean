-- Prove2me | solution 1 for measurableRealPairStrictCrossingCertificateV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:36:00.7848+00:00
-- url     : https://prove2.me/submissions/d3bc70e1-98b7-4a19-8f18-c1dac4a2dc0c

import Theorems.hex_09.hex_5a.Thm_Kyprianou_Ch05_monotonePassageClockBorelV1
import Theorems.hex_a9.hex_89.Thm_Kyprianou_Ch05_bivariateMarkedEventBorelV1
open Set Filter MeasureTheory Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A wholly coordinate-measurable test for an unkilled monotone
bivariate path having the marked strict crossing certificate. This
can be run on each finite held-constant prefix of a stopped path. -/
theorem solution
    (x : ℝ) (hx : 0 < x) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    ∃ C : Set (NNReal → ℝ × ℝ), MeasurableSet C ∧
      ∀ f g : NNReal → ℝ, Monotone f → Monotone g → g 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, ContinuousWithinAt g (Ici t) t) →
        ((fun t => (f t,g t)) ∈ C ↔ ∃ s : NNReal, 0 < s ∧
          (∀ r < s, g r ≤ x) ∧ x < g s ∧
          Function.leftLim g s ∈ Icc (0:ℝ) x ∧ g s-x ∈ A ∧
          x-Function.leftLim g s ∈ B ∧ f s-Function.leftLim f s ∈ T ∧
          Function.leftLim f s ∈ S) := by
  classical
  obtain ⟨u0,hu0,hUE⟩ := Kyprianou.Ch05.monotonePassageClockBorelV1 x hx
  let u (W : NNReal → ℝ × ℝ) := u0 (fun t => (W t).2)
  have hu : Measurable u := hu0.comp (measurable_pi_lambda _ fun t =>
    measurable_snd.comp (measurable_pi_apply t))
  obtain ⟨C,hC,hMark⟩ := Kyprianou.Ch05.bivariateMarkedEventBorelV1 u hu x T S B A hT hS hB hA
  refine ⟨C ∩ {W | u W ≠ ⊤},hC.inter ((measurableSet_singleton ⊤).compl.preimage hu),?_⟩
  intro f g hf hg hg0 hRf hRg
  let W (t : NNReal) := (f t,g t)
  let E : Set ENNReal := (fun r : NNReal => (r:ENNReal)) '' {t : NNReal | 0 < t ∧ x < g t}
  have hUE' : u W = sInf E := hUE g hg hg0
  have hF (s : NNReal) (hs : 0 < s) (hP : ∀ r < s, g r ≤ x) (hX : x < g s) :
      u W = (s:ENNReal) := by
    rw [hUE']
    apply le_antisymm
    · exact sInf_le ⟨s,⟨hs,hX⟩,rfl⟩
    · apply le_sInf
      rintro _ ⟨r,hr,rfl⟩
      apply ENNReal.coe_le_coe.mpr
      by_contra! hrs
      exact hr.2.not_ge (hP r hrs)
  have hBack (s : NNReal) (hs : u W = (s:ENNReal)) :
      ∀ r < s, g r ≤ x := by
    intro r hr
    by_cases hr₀ : r = 0
    · rw [hr₀,hg0]
      exact hx.le
    · by_contra! hbad
      have hle : u W ≤ (r:ENNReal) := by
        rw [hUE']
        exact sInf_le ⟨r,⟨pos_of_ne_zero hr₀,hbad⟩,rfl⟩
      rw [hs,ENNReal.coe_le_coe] at hle
      exact hr.not_ge hle
  have hM := hMark f g hf hg hRf hRg
  change (W ∈ C ∧ u W ≠ ⊤) ↔ _
  constructor
  · rintro ⟨hC',hFin⟩
    let s := (u W).toNNReal
    have he : u W = (s:ENNReal) := (ENNReal.coe_toNNReal hFin).symm
    obtain ⟨hs,hx,hL,hA',hB',hT',hS'⟩ := hM.mp hC'
    exact ⟨s,hs,hBack s he,hx,hL,hA',hB',hT',hS'⟩
  · rintro ⟨s,hs,hPr,hx,hL,hA',hB',hT',hS'⟩
    have he := hF s hs hPr hx
    have hs' : (u W).toNNReal = s := by rw [he,ENNReal.toNNReal_coe]
    refine ⟨hM.mpr ?_,by rw [he]; exact ENNReal.coe_ne_top⟩
    change 0 < (u W).toNNReal ∧ g (u W).toNNReal > x ∧
      Function.leftLim g (u W).toNNReal ∈ Icc (0:ℝ) x ∧
      g (u W).toNNReal-x ∈ A ∧ x-Function.leftLim g (u W).toNNReal ∈ B ∧
      f (u W).toNNReal-Function.leftLim f (u W).toNNReal ∈ T ∧
      Function.leftLim f (u W).toNNReal ∈ S
    rw [hs']
    exact ⟨hs,hx,hL,hA',hB',hT',hS'⟩
