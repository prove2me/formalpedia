-- Prove2me | solution 1 for Kyprianou.Ch05.strictMonoHitClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:25:46.573148+00:00
-- url     : https://prove2.me/submissions/1d409576-e0b3-4320-a05a-09218cd8058a

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

/-- A strictly increasing path that hits a level at a finite time has its strict upward passage infimum equal to that time. -/
theorem solution
    (f : NNReal → ℝ) (hf : StrictMono f) (s : NNReal) (x : ℝ)
    (hs : f s = x) :
    sInf ((fun t : NNReal => (t : ENNReal)) ''
      {t : NNReal | 0 < t ∧ x < f t}) = (s : ENNReal) := by
  let A := (fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t}
  change sInf A = (s : ENNReal)
  apply le_antisymm
  · by_contra! h
    by_cases htop : sInf A = ⊤
    · have hm : ((s+1 : NNReal) : ENNReal) ∈ A := by
        refine ⟨s+1,⟨by positivity,?_⟩,rfl⟩
        rw [← hs]
        exact hf (by simp)
      exact (ne_of_lt ENNReal.coe_lt_top) (top_le_iff.mp (htop ▸ sInf_le hm))
    · have hlt : s < (sInf A).toNNReal := by
        rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]
        exact h
      let u := (s+(sInf A).toNNReal)/2
      have hsu : s < u := by dsimp [u]; linarith
      have hut : u < (sInf A).toNNReal := by dsimp [u]; linarith
      have hum : (u : ENNReal) ∈ A := by
        refine ⟨u,⟨lt_of_le_of_lt bot_le hsu,?_⟩,rfl⟩
        rw [← hs]
        exact hf hsu
      have hle := sInf_le hum
      rw [← ENNReal.coe_toNNReal htop, ENNReal.coe_le_coe] at hle
      exact (not_lt_of_ge hle) hut
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    apply ENNReal.coe_le_coe.mpr
    by_contra! hlt
    have hh := hf hlt
    rw [hs] at hh
    exact (not_lt_of_ge hh.le) ht.2
