-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.exists_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:55:58.584859+00:00
-- url     : https://prove2.me/submissions/1a01aec7-0628-4d18-ba95-17eef953f426

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_CompanionTheory_JSBound_det_eq_submatrix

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
theorem _root_.solution {k : ℕ} (hk : k + 1 < n) (g : GL (Fin n) F) (hg : inP (k + 1) g) :
    ∃ t : GL (Fin (k + 1)) F, (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F) =
        (g : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) ∧
      (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F).det = (g : Matrix (Fin n) (Fin n) F).det := by
  obtain ⟨hg1, hg2⟩ := hg
  have hd := det_eq_submatrix hk.le (g : Matrix (Fin n) (Fin n) F) hg1
  have hdet : (g : Matrix (Fin n) (Fin n) F).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  have hdet' : ((g : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hk.le)
      (Fin.castLE hk.le)).det ≠ 0 := by
    rw [← hd]
    exact hdet
  exact ⟨Matrix.nonsingInvUnit ((g : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hk.le)
    (Fin.castLE hk.le)) (isUnit_iff_ne_zero.mpr hdet'), rfl, hd.symm⟩
end GlobalTheory.CompanionTheory.JSBound
