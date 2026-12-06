-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.chain_tower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:55:43.702192+00:00
-- url     : https://prove2.me/submissions/76b19155-181c-4273-a461-bf46025bbac2

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_fb.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestHeightBoundStatement
import Definitions.hex_be.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightLabelInvariantStatement
import Definitions.hex_a9.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBoundStatement
import Definitions.hex_9e.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MeanSlopeProportionalVolumeStatement
import Definitions.hex_4f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerT2Statement
import Definitions.hex_4d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerTheoremBStatement
import Definitions.hex_eb.hex_62.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerTheoremBAveragedStatement
import Definitions.hex_ee.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilTheoremStatement
import Definitions.hex_d8.hex_99.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerI3OfSemipositiveNefStatement
import Definitions.hex_00.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightI9PropertiesStatement
import Definitions.hex_88.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerT1LimitStatement
import Definitions.hex_f1.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DivSuppArithHolds
import Definitions.hex_ca.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueRationalStatementStatement
import Definitions.hex_54.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilInputsCombined
import Theorems.hex_e0.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Link_divSuppArith_holds
import Theorems.hex_10.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Top_test_height_bound_slope_flat
import Theorems.hex_4e.hex_ab.Thm_GlobalTheory_T_exists_unique_rational_statement
import Theorems.hex_2d.hex_4d.Thm_GlobalTheory_T_flag_height_I9_properties
import Theorems.hex_96.hex_75.Thm_GlobalTheory_T_flag_height_label_invariant
import Theorems.hex_bb.hex_77.Thm_GlobalTheory_T_flag_height_test_bound
import Theorems.hex_b8.hex_61.Thm_GlobalTheory_T_flag_variety_boundary_dimension_drop
import Theorems.hex_dc.hex_da.Thm_GlobalTheory_T_mean_slope_proportional_volume
import Theorems.hex_44.hex_f2.Thm_GlobalTheory_T_tower_I3_of_semipositive_nef
import Theorems.hex_f4.hex_3a.Thm_GlobalTheory_T_tower_T1_limit
import Theorems.hex_d6.hex_57.Thm_GlobalTheory_T_tower_T2
import Theorems.hex_91.hex_77.Thm_GlobalTheory_T_tower_theorem_B
import Theorems.hex_ac.hex_96.Thm_GlobalTheory_T_tower_theorem_B_averaged
import Theorems.hex_cf.hex_47.Thm_GlobalTheory_T_tower_weil_theorem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.test_height_bound : ∀ II : IntersectionSystem, ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) [Nonempty Ψ] (hh : RP Ψ N →ₗ[ℝ] ℝ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (C C' rd Lval : ℝ), 0 ≤ C → 0 ≤ C' → 1 ≤ rd → T.Proportional → I9 (Ψ := Ψ) (N := N) hh → T.PropF II C' rd Lval → T.SlopeLower II C rd Lval → hh (testPoly T.j) ≤ ((dimX Ψ N T.j : ℝ) + 1) * testDeg Ψ N T.j * (Fintype.card Ψ * ((min T.j (N - T.j) : ℕ) / 2 * Real.log (N + 1))) → T.LowerBoundAtBase II hh frob (2 * (C + C') + 3) rd Lval := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.test_height_bound_slope_flat | exact GlobalTheory.CompanionTheory.Ar.Top.test_height_bound_slope_flat | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.test_height_bound_slope_flat <;> assumption)
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
theorem solution : PB.FlagHeight → PB.Inputs → SuccessiveMinimaLowerBound → SuccessiveMinimaUpperBound →
    GroundTheory.Heights₂.Heights.AntisymPerturbation.Statement → GroundTheory.Heights₂.Heights.LowerBoundFree.GrassmannianHeightZTwo.Statement →
    ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
    [Nonempty Ψ] (T : RootTower Ψ N) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (C C' rd Lval : ℝ), 0 ≤ C → 0 ≤ C' → 1 ≤ rd →
    FrobShape frob → T.Proportional → T.I1 II → T.I2 II → T.A1 → T.ModelNefStatement → T.M2 → T.ANef → T.I5 II → T.I6 II →
    T.I7 → T.I8 II (hhFl Ψ N II) → T.Prop6 II frob → T.PropA II → T.PropF II C' rd Lval → T.VolEq →
    T.SlopeLower II C rd Lval → T.T1 II ∧ T.ThmB II (hhFl Ψ N II) ∧ T.T2 II (2 * C + 3 * C' + 5) rd Lval ∧
      T.MeanSlope II (2 * C + 3 * C' + 5) rd Lval := by
  intro hFH hIn hZ1 hZ2 hAP hG II hII Ψ _ _ N _ T frob C C' rd Lval hC hC' hrd hfs hP hI1 hI2 hA1 hM1 hM2 hAN
    hI5 hI6 hI7 hI8 hP6 hPA hPF hVol hSL
  have hN : 2 ≤ N := by have := T.j_pos; have := T.j_lt; omega
  have hI3 : T.I3 := GlobalTheory.T.tower_I3_of_semipositive_nef Ψ N T hA1 hM1 hM2 hAN
  have hT1 : T.T1 II := GlobalTheory.T.tower_T1_limit II Ψ N T hP hI2 hI3
  have hW : T.ThmW II := GlobalTheory.T.tower_weil_theorem hIn.2.2.2.2.2.1 GlobalTheory.T.exists_unique_rational_statement GlobalTheory.CompanionTheory.Ar.Link.divSuppArith_holds hZ1 hZ2
    II hII Ψ N T hP hI1 hI2 hI3 hI5 hI6 hI7
  have hI9 : I9 (Ψ := Ψ) (N := N) (hhFl Ψ N II) := GlobalTheory.T.flag_height_I9_properties hFH hIn II hII Ψ N hN
  have hB : T.ThmB II (hhFl Ψ N II) := GlobalTheory.T.tower_theorem_B hAP II Ψ N T (hhFl Ψ N II) hP hW hI8 hI9
  have he : GroundTheory.Heights₂.Heights.antisymDegree Ψ N = dimFl Ψ N := by
    simp [GroundTheory.Heights₂.Heights.antisymDegree, dimFl, Nat.choose_two_right]
  have hAr := (GlobalTheory.T.flag_variety_boundary_dimension_drop Ψ N hN).1
  rw [he] at hAr
  have hLab : LabelInv (Ψ := Ψ) (N := N) (hhFl Ψ N II) := GlobalTheory.T.flag_height_label_invariant II hII Ψ N hN hAr
  have hBA : T.ThmBA II (hhFl Ψ N II) := GlobalTheory.T.tower_theorem_B_averaged II Ψ N T (hhFl Ψ N II) hB hPA hLab
  have hTest : HhTestBound T.j (hhFl Ψ N II) := GlobalTheory.T.flag_height_test_bound hG hIn II hII Ψ N T.j T.j_pos T.j_lt
  have hA0 : T.LowerBoundAtBase II (hhFl Ψ N II) frob (2 * (C + C') + 3) rd Lval :=
    GlobalTheory.T.test_height_bound II Ψ N T (hhFl Ψ N II) frob C C' rd Lval hC hC' hrd hP hI9 hPF hSL hTest
  have hK : (0 : ℝ) ≤ 2 * (C + C') + 3 := by linarith
  have hT2' := GlobalTheory.T.tower_T2 II Ψ N T (hhFl Ψ N II) frob (2 * (C + C') + 3) C' rd Lval hK hC' hrd hP hfs hI9 hP6
    hBA hPF hA0
  have hEq : 2 * (C + C') + 3 + C' + 2 = 2 * C + 3 * C' + 5 := by ring
  rw [hEq] at hT2'
  exact ⟨hT1, hB, hT2', GlobalTheory.T.mean_slope_proportional_volume II Ψ N T _ rd Lval hP hVol hT2'⟩
