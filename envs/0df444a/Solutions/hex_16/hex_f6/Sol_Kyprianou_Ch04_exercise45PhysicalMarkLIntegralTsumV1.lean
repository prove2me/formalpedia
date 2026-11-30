-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45PhysicalMarkLIntegralTsumV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:16:26.708554+00:00
-- url     : https://prove2.me/submissions/0bc1497b-6611-486b-9f5f-9aaa3b4fb946

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- A physical jump-window nonnegative integral is a marked sum over times. -/
theorem solution {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (hX : Measurable (fun t => X t w)) (hL : Measurable (fun t => L t w))
    (T : NNReal) (B : Set ℝ) (hB : MeasurableSet B) (h0 : 0 ∉ B)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in Icc (0 : ℝ) (T : ℝ) ×ˢ B, g z.2 ∂(Kyprianou.Ch04.pathJumpMeasure X L w)) =
      ∑' s : Ioc (0 : NNReal) T, if X s w - L s w ∈ B then g (X s w - L s w) else 0 := by
  let d : NNReal → ℝ := fun t => X t w - L t w
  let p : NNReal → ℝ × ℝ := fun t => ((t : ℝ),d t)
  let J : Set NNReal := {t | 0 < t ∧ X t w ≠ L t w}
  let R : Set (ℝ × ℝ) := Icc (0 : ℝ) (T : ℝ) ×ˢ B
  have hp : Measurable p := NNReal.continuous_coe.measurable.prodMk (hX.sub hL)
  have hR : MeasurableSet R := measurableSet_Icc.prod hB
  have hJ : MeasurableSet J := (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_eq_fun hX hL).compl
  change (∫⁻ z in R, g z.2 ∂Measure.map p (Measure.count.restrict J)) = _
  rw [Measure.restrict_map hp hR, lintegral_map (f := fun z : ℝ × ℝ => g z.2) (hg.comp measurable_snd) hp,
    Measure.restrict_restrict (hp hR)]
  have he : p ⁻¹' R ∩ J = Ioc (0 : NNReal) T ∩ d ⁻¹' B := by
    ext t
    constructor
    · intro ht
      exact ⟨⟨ht.2.1,by exact_mod_cast ht.1.1.2⟩,ht.1.2⟩
    · intro ht
      refine ⟨⟨⟨by positivity,by exact_mod_cast ht.1.2⟩,ht.2⟩,ht.1.1,?_⟩
      intro h
      exact h0 (by simpa [d,h] using ht.2)
  have hd : Measurable d := hX.sub hL
  rw [he, inter_comm, ← Measure.restrict_restrict (hd hB), ← lintegral_indicator (hd hB)]
  rw [← lintegral_indicator measurableSet_Ioc, lintegral_count]
  let k : NNReal → ℝ≥0∞ := (d ⁻¹' B).indicator (fun a => g (p a).2)
  change (∑' a, (Ioc (0 : NNReal) T).indicator k a) = _
  rw [← tsum_subtype (s := Ioc (0 : NNReal) T) (f := k)]
  apply tsum_congr
  intro t
  simp [k,Set.indicator_apply,d,p]
