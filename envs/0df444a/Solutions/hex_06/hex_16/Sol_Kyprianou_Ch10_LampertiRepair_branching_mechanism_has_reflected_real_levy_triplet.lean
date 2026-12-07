-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.branching_mechanism_has_reflected_real_levy_triplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:50:57.715061+00:00
-- url     : https://prove2.me/submissions/a4d0fd07-1dd7-457d-8b03-86d534dd2e26

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (T : Mechanism.Parameters) :
    ∃ B : LevyKhintchineTriple, B.drift = -T.drift ∧ B.gaussianVariance = T.gaussianVariance ∧
      B.levyMeasure = T.jumps.map (fun x : Time => -(x : ℝ)) ∧ B.levyMeasure (Ici 0) = 0 := by
  let f : Time → ℝ := fun x => -(x : ℝ)
  have hf : Measurable f := (measurable_subtype_coe : Measurable ((↑) : ℝ≥0 → ℝ)).neg
  let ν := T.jumps.map f
  have hn : ν {0} = 0 := by
    rw [show ν {0} = T.jumps (f ⁻¹' ({0} : Set ℝ)) from Measure.map_apply hf (measurableSet_singleton _)]
    have he : f ⁻¹' ({0} : Set ℝ) = ({0} : Set Time) := by ext x; simp [f]
    rw [he,T.no_zero_atom]
  have hI : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ⊤ := by
    change (∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂T.jumps.map f) < ⊤
    rw [lintegral_map (by fun_prop) hf]
    convert T.second_order_integrable using 1
    congr with x
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    simp only [f,neg_sq, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
  refine ⟨⟨-T.drift,T.gaussianVariance,ν,⟨hn,hI⟩⟩,rfl,rfl,rfl,?_⟩
  change ν (Ici 0) = 0
  rw [show ν (Ici 0) = T.jumps (f ⁻¹' (Ici (0 : ℝ))) from Measure.map_apply hf measurableSet_Ici]
  have hpre : f ⁻¹' (Ici (0 : ℝ)) = ({0} : Set Time) := by
    ext x
    change 0 ≤ -(x : ℝ) ↔ x = 0
    constructor
    · intro h
      exact NNReal.coe_eq_zero.mp (le_antisymm (by linarith) x.coe_nonneg)
    · rintro rfl
      simp
  rw [hpre,T.no_zero_atom]
