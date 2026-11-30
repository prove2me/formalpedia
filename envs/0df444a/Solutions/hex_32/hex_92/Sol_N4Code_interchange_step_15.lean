-- Prove2me | solution 1 for N4Code.interchange_step_15
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:14.577956+00:00
-- url     : https://prove2.me/submissions/042f2fdd-4368-4171-93bd-933cad2fde25

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_5d.hex_a7.Thm_N4Code_step_12
import Theorems.hex_7f.hex_fe.Thm_N4Code_universalBetter_of_equal_left
import Theorems.hex_ec.hex_c2.Thm_N4Code_universalBetter_of_equal_right
import Theorems.hex_6b.hex_61.Thm_N4Code_count_rho15_1
import Theorems.hex_c4.hex_83.Thm_N4Code_count_rho15_2
import Theorems.hex_63.hex_d2.Thm_N4Code_count_rho15_4
import Theorems.hex_dd.hex_41.Thm_N4Code_totalCounts_rowPermutedCode_rho15
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (h1 : 0 < count C 1) (h4 : 0 < count C 4) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1,2,3,4,5,6} = n ∧
      count C' 1 + count C' 2 + count C' 4 < count C 1 + count C 2 + count C 4 := by
  let D := rowPermutedCode rho15 C
  have htotD : totalCounts D {1,2,3,4,5,6} = n := totalCounts_rowPermutedCode_rho15 C h
  have h1D : 0 < count D 1 := by rw [count_rho15_1 C h]; exact h1
  have h2D : 0 < count D 2 := by rw [count_rho15_2 C h]; exact h4
  rcases step_12 D htotD h1D h2D with ⟨D₂, hbD, htD, hmD⟩
  let E := rowPermutedCode rho15 D₂
  have htotE : totalCounts E {1,2,3,4,5,6} = n := totalCounts_rowPermutedCode_rho15 D₂ htD
  have hbetterE : UniversalBetter E C := by
    have hEqED : UniversalEqual E D₂ := universalEqual_of_equivalent D₂ E (rowPermutedCode_equiv rho15 D₂)
    have hbetterED : UniversalBetter E D := universalBetter_of_equal_left E D₂ D hEqED hbD
    have hEqDC : UniversalEqual D C := universalEqual_of_equivalent C D (rowPermutedCode_equiv rho15 C)
    exact universalBetter_of_equal_right E D C hbetterED hEqDC
  have hmeasE : count E 1 + count E 2 + count E 4 < count C 1 + count C 2 + count C 4 := by
    rw [count_rho15_1 D₂ htD, count_rho15_2 D₂ htD, count_rho15_4 D₂ htD]
    rw [count_rho15_1 C h, count_rho15_2 C h, count_rho15_4 C h] at hmD
    omega
  exact ⟨E, hbetterE, htotE, hmeasE⟩
end N4Code
