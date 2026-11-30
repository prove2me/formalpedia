-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.col_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:29.412386+00:00
-- url     : https://prove2.me/submissions/7c6917ed-bcaf-432a-959a-753e60d6c896

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_CompanionTheory_JSBound_cM_apply_neg
import Theorems.hex_23.hex_78.Thm_GlobalTheory_CompanionTheory_JSBound_cM_add
import Theorems.hex_b6.hex_12.Thm_GlobalTheory_CompanionTheory_JSBound_col_coe
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.JSBound
section Algebra
variable {F : Type} [Field F] {n : ℕ}
private theorem cM_mul_cM_eq_zero (k : ℕ) (x y : Fin (k + 1) → F) :
    cM n k x * cM n k y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : (l : ℕ) = k + 1
  · rw [cM_apply_neg k y (fun h => absurd h.2 (by omega)), mul_zero]
  · rw [cM_apply_neg k x (fun h => hl h.1), zero_mul]
end Algebra
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
end Local
end GlobalTheory.CompanionTheory.JSBound
end
end

set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution (k : ℕ) (x y : Fin (k + 1) → F) :
    col n k (x + y) = col n k x * col n k y := by
  apply Units.ext
  rw [Units.val_mul, col_coe, col_coe, col_coe, cM_add, add_mul, one_mul, mul_add, mul_one,
    cM_mul_cM_eq_zero, add_zero]
  abel
end GlobalTheory.CompanionTheory.JSBound
