-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.col_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:14.511471+00:00
-- url     : https://prove2.me/submissions/95fb25e3-64c4-40c7-a2bc-0bc0e6edbae6

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fa.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CMEqZeroOfNe
import Theorems.hex_03.hex_c4.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_cM_eq_zero_of_ne
import Theorems.hex_14.hex_08.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_col_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
variable {F : Type} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
theorem _root_.solution (k : ℕ) (x : Fin (k + 1) → F) : col n k x ∈ unipotent F n := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hij' : (j : ℕ) < i := hij
    rw [col_val, Matrix.add_apply, Matrix.one_apply_ne (by intro e; subst e; omega),
      cM_eq_zero_of_ne x (by omega), add_zero]
  · rw [col_val, Matrix.add_apply, Matrix.one_apply_eq, cM_eq_zero_of_ne x (by omega), add_zero]
end GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
