-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.psiN_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:27.993808+00:00
-- url     : https://prove2.me/submissions/07ff7b62-801d-4fb5-90e8-5b63ea054145

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fa.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CMEqZeroOfNe
import Theorems.hex_14.hex_08.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_col_val
import Theorems.hex_ed.hex_4e.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_superdiagSum_cM
import Theorems.hex_6c.hex_95.Thm_GroundTheory_Automorphic_Whittaker_superdiagSum_add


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
theorem _root_.solution (ψ : AddChar F ℂ) {k : ℕ} (hk : k + 1 < n) (x : Fin (k + 1) → F) :
    Whittaker.psiN ψ (col n k x) = ψ (x (Fin.last k)) := by
  rw [Whittaker.psiN, col_val, Whittaker.superdiagSum_add, Whittaker.superdiagSum_one, zero_add,
    superdiagSum_cM hk]
end GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
