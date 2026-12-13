-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperExitPathFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:22.087325+00:00
-- url     : https://prove2.me/submissions/e04b6a8d-b707-4c30-943a-824bdede5b46

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d4.hex_a7.Thm_RefractedLevy2010_Bridges_inclusiveEntranceClock
import Theorems.hex_80.hex_ba.Thm_RefractedLevy2010_Bridges_rationalEntranceFunctional

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (q a b : ℝ) (hq : 0 ≤ q) :
    ∃ F : ℝ × (ℝ≥0 → ℝ) → ℝ, Measurable F ∧ (∀ p, 0 ≤ F p ∧ F p ≤ 1) ∧
      ∀ x : ℝ, ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        let U : ℝ≥0 → Unit → ℝ := fun t _ => x+f t
        F (x,f) = if upper U a () < lower U b () then Real.exp (-q*(upper U a ()).toReal) else 0 := by
  classical
  let Tu (p : ℝ × (ℝ≥0 → ℝ)) : ℝ≥0∞ :=
      ⨅ r : ℚ, if p.1 + p.2 ((r : ℝ).toNNReal) ∈ Ioi a then
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤
  let Tl (p : ℝ × (ℝ≥0 → ℝ)) : ℝ≥0∞ :=
      ⨅ r : ℚ, if p.1 + p.2 ((r : ℝ).toNNReal) ∈ Iio b then
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤
  have hu := Bridges.rationalEntranceFunctional (Ioi a) isOpen_Ioi
  have hl := Bridges.rationalEntranceFunctional (Iio b) isOpen_Iio
  let F (p : ℝ × (ℝ≥0 → ℝ)) := if Tu p < Tl p then Real.exp (-q*(Tu p).toReal) else 0
  have hmu : Measurable Tu := hu.1
  have hml : Measurable Tl := hl.1
  refine ⟨F,((measurable_const.mul hmu.ennreal_toReal).exp).ite (measurableSet_lt hmu hml)
    measurable_const,?_,?_⟩
  · intro p
    dsimp [F]
    split
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)⟩
    · norm_num
  · intro x f hf
    let W (t : ℝ≥0) := x+f t
    have hR : ContinuousWithinAt W (Ici 0) 0 := continuousWithinAt_const.add (hf 0)
    have hu' := (hu.2 x f hf).trans (Bridges.inclusiveEntranceClock W (Ioi a) isOpen_Ioi hR).symm
    have hl' := (hl.2 x f hf).trans (Bridges.inclusiveEntranceClock W (Iio b) isOpen_Iio hR).symm
    dsimp only
    change (if Tu (x,f) < Tl (x,f) then _ else 0) = _
    rw [show Tu (x,f) = upper (fun t (_ : Unit) => W t) a () from hu',
      show Tl (x,f) = lower (fun t (_ : Unit) => W t) b () from hl']
