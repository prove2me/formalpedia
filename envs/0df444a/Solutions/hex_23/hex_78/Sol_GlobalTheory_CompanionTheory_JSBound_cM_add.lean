-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.cM_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:42.422959+00:00
-- url     : https://prove2.me/submissions/fe82ad61-3e66-40bb-b8c4-a8820094816b

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_57.hex_7f.Thm_GlobalTheory_CompanionTheory_JSBound_cM_apply_pos
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_CompanionTheory_JSBound_cM_apply_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution (k : ℕ) (x y : Fin (k + 1) → F) :
    cM n k (x + y) = cM n k x + cM n k y := by
  ext i j
  rw [Matrix.add_apply]
  by_cases h : (j : ℕ) = k + 1 ∧ (i : ℕ) < k + 1
  · rw [cM_apply_pos k _ h.1 h.2, cM_apply_pos k _ h.1 h.2, cM_apply_pos k _ h.1 h.2, Pi.add_apply]
  · rw [cM_apply_neg k _ h, cM_apply_neg k _ h, cM_apply_neg k _ h, add_zero]
end GlobalTheory.CompanionTheory.JSBound
