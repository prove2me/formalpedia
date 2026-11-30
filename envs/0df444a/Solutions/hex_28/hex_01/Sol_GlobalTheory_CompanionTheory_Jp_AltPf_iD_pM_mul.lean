-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.iD_pM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:10:12.637462+00:00
-- url     : https://prove2.me/submissions/855aef43-4c58-4704-a39f-440ba2aaa0ba

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_lowerRightBlock_parabolic_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution {k : Type} [Field k] (a d : GL (Fin n) k) (b : Matrix (Fin n) (Fin n) k)
    (g : GL (Ix n) k) : iD (pM a d b * g) = iD g := by
  unfold iD
  rw [lowerRightBlock_parabolic_mul, Matrix.rank_mul_eq_right_of_isUnit_det]
  exact (Matrix.isUnit_iff_isUnit_det _).1 d.isUnit
end GlobalTheory.CompanionTheory.Jp.AltPf
