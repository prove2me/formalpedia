-- Prove2me | solution 1 for GlobalTheory.GxConj.Dl_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:52.30902+00:00
-- url     : https://prove2.me/submissions/696f2f1d-300f-44f8-bdc5-eac3aca4451e

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_b6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GxDoubleCoset
import Theorems.hex_4c.hex_4e.Thm_GlobalTheory_GxConj_sub_mul_left
import Theorems.hex_31.hex_b0.Thm_GlobalTheory_GxConj_sub_mul_right
import Theorems.hex_3b.hex_bb.Thm_GlobalTheory_GxConj_det_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ComplexConjugate ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
noncomputable section
open GlobalTheory GlobalTheory.GxConj
variable {r n : ℕ}
namespace GlobalTheory.GxConj
theorem _root_.solution (Z P Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hP : LoUni P) (hQ : LoUni Q) (l : ℕ) :
    Formalism.L2.SG.RealObj.Dl (P * Z * Qᵀ) l = Formalism.L2.SG.RealObj.Dl Z l := by
  unfold Formalism.L2.SG.RealObj.Dl
  split_ifs with h
  · rw [sub_mul_right h Q _ _ hQ.1, sub_mul_left h P _ _ hP.1, det_mul, det_mul, det_transpose,
      det_sub h hP, det_sub h hQ, one_mul, mul_one]
  · rfl
end GlobalTheory.GxConj
