-- Prove2me | solution 1 for D1Bound5.oneSmallCutoffRows_finiteN2FixedBound
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:24:25.502228+00:00
-- url     : https://prove2.me/submissions/2c145205-609d-49be-bf16-b7f4ec07f645

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Definitions.hex_a9.hex_6e.Def_D1Bound5_OneSmallN2FixedArithmetic_Definitions
import Theorems.hex_49.hex_32.Thm_D1Bound5_finiteN2CutoffWeights_0_valid
import Theorems.hex_44.hex_e4.Thm_D1Bound5_finiteN2CutoffWeights_10_valid
import Theorems.hex_68.hex_1b.Thm_D1Bound5_finiteN2CutoffWeights_11_valid
import Theorems.hex_53.hex_ab.Thm_D1Bound5_finiteN2CutoffWeights_12_valid
import Theorems.hex_76.hex_8d.Thm_D1Bound5_finiteN2CutoffWeights_13_valid
import Theorems.hex_f5.hex_02.Thm_D1Bound5_finiteN2CutoffWeights_14_valid
import Theorems.hex_f5.hex_2b.Thm_D1Bound5_finiteN2CutoffWeights_15_valid
import Theorems.hex_26.hex_10.Thm_D1Bound5_finiteN2CutoffWeights_16_valid
import Theorems.hex_30.hex_78.Thm_D1Bound5_finiteN2CutoffWeights_17_valid
import Theorems.hex_68.hex_e5.Thm_D1Bound5_finiteN2CutoffWeights_18_valid
import Theorems.hex_eb.hex_8f.Thm_D1Bound5_finiteN2CutoffWeights_19_valid
import Theorems.hex_2f.hex_ed.Thm_D1Bound5_finiteN2CutoffWeights_1_valid
import Theorems.hex_89.hex_4c.Thm_D1Bound5_finiteN2CutoffWeights_20_valid
import Theorems.hex_28.hex_ce.Thm_D1Bound5_finiteN2CutoffWeights_21_valid
import Theorems.hex_31.hex_9d.Thm_D1Bound5_finiteN2CutoffWeights_22_valid
import Theorems.hex_ef.hex_7e.Thm_D1Bound5_finiteN2CutoffWeights_23_valid
import Theorems.hex_17.hex_e1.Thm_D1Bound5_finiteN2CutoffWeights_24_valid
import Theorems.hex_96.hex_2f.Thm_D1Bound5_finiteN2CutoffWeights_25_valid
import Theorems.hex_fe.hex_38.Thm_D1Bound5_finiteN2CutoffWeights_26_valid
import Theorems.hex_84.hex_6a.Thm_D1Bound5_finiteN2CutoffWeights_27_valid
import Theorems.hex_8d.hex_1f.Thm_D1Bound5_finiteN2CutoffWeights_28_valid
import Theorems.hex_d8.hex_d8.Thm_D1Bound5_finiteN2CutoffWeights_29_valid
import Theorems.hex_de.hex_8a.Thm_D1Bound5_finiteN2CutoffWeights_2_valid
import Theorems.hex_ba.hex_01.Thm_D1Bound5_finiteN2CutoffWeights_30_valid
import Theorems.hex_67.hex_80.Thm_D1Bound5_finiteN2CutoffWeights_31_valid
import Theorems.hex_e0.hex_3a.Thm_D1Bound5_finiteN2CutoffWeights_32_valid
import Theorems.hex_cd.hex_d8.Thm_D1Bound5_finiteN2CutoffWeights_33_valid
import Theorems.hex_aa.hex_b9.Thm_D1Bound5_finiteN2CutoffWeights_34_valid
import Theorems.hex_cd.hex_9a.Thm_D1Bound5_finiteN2CutoffWeights_35_valid
import Theorems.hex_53.hex_8f.Thm_D1Bound5_finiteN2CutoffWeights_36_valid
import Theorems.hex_53.hex_02.Thm_D1Bound5_finiteN2CutoffWeights_37_valid
import Theorems.hex_e0.hex_8e.Thm_D1Bound5_finiteN2CutoffWeights_38_valid
import Theorems.hex_8d.hex_17.Thm_D1Bound5_finiteN2CutoffWeights_39_valid
import Theorems.hex_b8.hex_c4.Thm_D1Bound5_finiteN2CutoffWeights_3_valid
import Theorems.hex_2b.hex_80.Thm_D1Bound5_finiteN2CutoffWeights_40_valid
import Theorems.hex_4d.hex_21.Thm_D1Bound5_finiteN2CutoffWeights_41_valid
import Theorems.hex_0e.hex_26.Thm_D1Bound5_finiteN2CutoffWeights_42_valid
import Theorems.hex_6a.hex_64.Thm_D1Bound5_finiteN2CutoffWeights_43_valid
import Theorems.hex_b3.hex_ba.Thm_D1Bound5_finiteN2CutoffWeights_44_valid
import Theorems.hex_e3.hex_2f.Thm_D1Bound5_finiteN2CutoffWeights_45_valid
import Theorems.hex_2b.hex_f2.Thm_D1Bound5_finiteN2CutoffWeights_46_valid
import Theorems.hex_1c.hex_b2.Thm_D1Bound5_finiteN2CutoffWeights_47_valid
import Theorems.hex_05.hex_48.Thm_D1Bound5_finiteN2CutoffWeights_48_valid
import Theorems.hex_e0.hex_ac.Thm_D1Bound5_finiteN2CutoffWeights_49_valid
import Theorems.hex_4a.hex_15.Thm_D1Bound5_finiteN2CutoffWeights_4_valid
import Theorems.hex_45.hex_29.Thm_D1Bound5_finiteN2CutoffWeights_50_valid
import Theorems.hex_da.hex_bb.Thm_D1Bound5_finiteN2CutoffWeights_51_valid
import Theorems.hex_0f.hex_c3.Thm_D1Bound5_finiteN2CutoffWeights_52_valid
import Theorems.hex_47.hex_dd.Thm_D1Bound5_finiteN2CutoffWeights_53_valid
import Theorems.hex_3c.hex_60.Thm_D1Bound5_finiteN2CutoffWeights_54_valid
import Theorems.hex_3b.hex_04.Thm_D1Bound5_finiteN2CutoffWeights_55_valid
import Theorems.hex_27.hex_59.Thm_D1Bound5_finiteN2CutoffWeights_56_valid
import Theorems.hex_ca.hex_95.Thm_D1Bound5_finiteN2CutoffWeights_5_valid
import Theorems.hex_93.hex_bc.Thm_D1Bound5_finiteN2CutoffWeights_6_valid
import Theorems.hex_87.hex_f2.Thm_D1Bound5_finiteN2CutoffWeights_7_valid
import Theorems.hex_ba.hex_07.Thm_D1Bound5_finiteN2CutoffWeights_8_valid
import Theorems.hex_0a.hex_a7.Thm_D1Bound5_finiteN2CutoffWeights_9_valid

section
namespace D1Bound5
open QuadInt







set_option maxRecDepth 100000
set_option maxHeartbeats 0





































































































































































































































/-- Each of the57 actual cutoff triples has exact coefficient-square
certificates for the manuscript's M2, computed from the proved N2
integer coefficient vectors. -/
theorem _root_.solution (r : OneSmallCutoffRow)
    (hr : r ∈ oneSmallCutoffRows) :
    ∃ w : Fin 3 → Fin 2 → Fin 3 → ℚ, FiniteN2FixedBound r w := by
  simp only [oneSmallCutoffRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨finiteN2CutoffWeights_0,finiteN2CutoffWeights_0_valid⟩
  · exact ⟨finiteN2CutoffWeights_1,finiteN2CutoffWeights_1_valid⟩
  · exact ⟨finiteN2CutoffWeights_2,finiteN2CutoffWeights_2_valid⟩
  · exact ⟨finiteN2CutoffWeights_3,finiteN2CutoffWeights_3_valid⟩
  · exact ⟨finiteN2CutoffWeights_4,finiteN2CutoffWeights_4_valid⟩
  · exact ⟨finiteN2CutoffWeights_5,finiteN2CutoffWeights_5_valid⟩
  · exact ⟨finiteN2CutoffWeights_6,finiteN2CutoffWeights_6_valid⟩
  · exact ⟨finiteN2CutoffWeights_7,finiteN2CutoffWeights_7_valid⟩
  · exact ⟨finiteN2CutoffWeights_8,finiteN2CutoffWeights_8_valid⟩
  · exact ⟨finiteN2CutoffWeights_9,finiteN2CutoffWeights_9_valid⟩
  · exact ⟨finiteN2CutoffWeights_10,finiteN2CutoffWeights_10_valid⟩
  · exact ⟨finiteN2CutoffWeights_11,finiteN2CutoffWeights_11_valid⟩
  · exact ⟨finiteN2CutoffWeights_12,finiteN2CutoffWeights_12_valid⟩
  · exact ⟨finiteN2CutoffWeights_13,finiteN2CutoffWeights_13_valid⟩
  · exact ⟨finiteN2CutoffWeights_14,finiteN2CutoffWeights_14_valid⟩
  · exact ⟨finiteN2CutoffWeights_15,finiteN2CutoffWeights_15_valid⟩
  · exact ⟨finiteN2CutoffWeights_16,finiteN2CutoffWeights_16_valid⟩
  · exact ⟨finiteN2CutoffWeights_17,finiteN2CutoffWeights_17_valid⟩
  · exact ⟨finiteN2CutoffWeights_18,finiteN2CutoffWeights_18_valid⟩
  · exact ⟨finiteN2CutoffWeights_19,finiteN2CutoffWeights_19_valid⟩
  · exact ⟨finiteN2CutoffWeights_20,finiteN2CutoffWeights_20_valid⟩
  · exact ⟨finiteN2CutoffWeights_21,finiteN2CutoffWeights_21_valid⟩
  · exact ⟨finiteN2CutoffWeights_22,finiteN2CutoffWeights_22_valid⟩
  · exact ⟨finiteN2CutoffWeights_23,finiteN2CutoffWeights_23_valid⟩
  · exact ⟨finiteN2CutoffWeights_24,finiteN2CutoffWeights_24_valid⟩
  · exact ⟨finiteN2CutoffWeights_25,finiteN2CutoffWeights_25_valid⟩
  · exact ⟨finiteN2CutoffWeights_26,finiteN2CutoffWeights_26_valid⟩
  · exact ⟨finiteN2CutoffWeights_27,finiteN2CutoffWeights_27_valid⟩
  · exact ⟨finiteN2CutoffWeights_28,finiteN2CutoffWeights_28_valid⟩
  · exact ⟨finiteN2CutoffWeights_29,finiteN2CutoffWeights_29_valid⟩
  · exact ⟨finiteN2CutoffWeights_30,finiteN2CutoffWeights_30_valid⟩
  · exact ⟨finiteN2CutoffWeights_31,finiteN2CutoffWeights_31_valid⟩
  · exact ⟨finiteN2CutoffWeights_32,finiteN2CutoffWeights_32_valid⟩
  · exact ⟨finiteN2CutoffWeights_33,finiteN2CutoffWeights_33_valid⟩
  · exact ⟨finiteN2CutoffWeights_34,finiteN2CutoffWeights_34_valid⟩
  · exact ⟨finiteN2CutoffWeights_35,finiteN2CutoffWeights_35_valid⟩
  · exact ⟨finiteN2CutoffWeights_36,finiteN2CutoffWeights_36_valid⟩
  · exact ⟨finiteN2CutoffWeights_37,finiteN2CutoffWeights_37_valid⟩
  · exact ⟨finiteN2CutoffWeights_38,finiteN2CutoffWeights_38_valid⟩
  · exact ⟨finiteN2CutoffWeights_39,finiteN2CutoffWeights_39_valid⟩
  · exact ⟨finiteN2CutoffWeights_40,finiteN2CutoffWeights_40_valid⟩
  · exact ⟨finiteN2CutoffWeights_41,finiteN2CutoffWeights_41_valid⟩
  · exact ⟨finiteN2CutoffWeights_42,finiteN2CutoffWeights_42_valid⟩
  · exact ⟨finiteN2CutoffWeights_43,finiteN2CutoffWeights_43_valid⟩
  · exact ⟨finiteN2CutoffWeights_44,finiteN2CutoffWeights_44_valid⟩
  · exact ⟨finiteN2CutoffWeights_45,finiteN2CutoffWeights_45_valid⟩
  · exact ⟨finiteN2CutoffWeights_46,finiteN2CutoffWeights_46_valid⟩
  · exact ⟨finiteN2CutoffWeights_47,finiteN2CutoffWeights_47_valid⟩
  · exact ⟨finiteN2CutoffWeights_48,finiteN2CutoffWeights_48_valid⟩
  · exact ⟨finiteN2CutoffWeights_49,finiteN2CutoffWeights_49_valid⟩
  · exact ⟨finiteN2CutoffWeights_50,finiteN2CutoffWeights_50_valid⟩
  · exact ⟨finiteN2CutoffWeights_51,finiteN2CutoffWeights_51_valid⟩
  · exact ⟨finiteN2CutoffWeights_52,finiteN2CutoffWeights_52_valid⟩
  · exact ⟨finiteN2CutoffWeights_53,finiteN2CutoffWeights_53_valid⟩
  · exact ⟨finiteN2CutoffWeights_54,finiteN2CutoffWeights_54_valid⟩
  · exact ⟨finiteN2CutoffWeights_55,finiteN2CutoffWeights_55_valid⟩
  · exact ⟨finiteN2CutoffWeights_56,finiteN2CutoffWeights_56_valid⟩

end D1Bound5
end
