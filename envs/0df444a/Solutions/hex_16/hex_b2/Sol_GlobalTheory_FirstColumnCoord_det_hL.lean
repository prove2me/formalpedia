-- Prove2me | solution 1 for GlobalTheory.FirstColumnCoord.det_hL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:39:43.403374+00:00
-- url     : https://prove2.me/submissions/e85288c2-803f-4c91-97b6-bd5d8f4e8c0e

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
import Theorems.hex_3f.hex_c3.Thm_GlobalTheory_FirstColumnCoord_det_blk
import Theorems.hex_6f.hex_3d.Thm_GlobalTheory_FirstColumnCoord_xc_ne
import Theorems.hex_32.hex_d9.Thm_GlobalTheory_FirstColumnCoord_mm_eq
import Theorems.hex_fb.hex_fc.Thm_GlobalTheory_GLFirstColumn_det_blk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}
variable (s : (Fin (k + 1) → ℂ) → Fin (k + 1) → Fin (k + 1) → ℂ)
variable {s} (hs : ∀ x, x ≠ 0 → (Matrix.of (s x)).det = 1 ∧ ∀ a, s x a 0 = x a)
include hs
namespace GlobalTheory.FirstColumnCoord
theorem _root_.solution (g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hg : g.det ≠ 0) : (hL s g).det = g.det := by
  have h1 : (mm s g).det = g.det := by rw [mm, Matrix.det_mul, (hs _ (xc_ne g hg)).1, mul_one]
  exact (det_blk _ _).symm.trans ((congrArg Matrix.det (mm_eq hs g hg)).symm.trans h1)
end GlobalTheory.FirstColumnCoord
