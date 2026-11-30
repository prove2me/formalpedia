-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt.reflB_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:47:38.253073+00:00
-- url     : https://prove2.me/submissions/ea5d8aa5-39a8-4d0a-8088-9bb8113da263

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
import Theorems.hex_11.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_reflB_mulVec
import Theorems.hex_a4.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_herm_proj
import Theorems.hex_8d.hex_6b.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_smul_left
import Theorems.hex_13.hex_f1.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_sub_left
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {m : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
theorem _root_.solution {Bs : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hon : ∀ a b, herm (Hpk k r) (Bs a) (Bs b) = if a = b then 1 else 0) :
    reflB (k := k) (r := r) Bs * reflB Bs = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  set x : Fin (2 * r + k + 1) → ℂ := Pi.single i 1
  rw [reflB_mulVec Bs x, reflB_mulVec Bs]
  have hP : ∀ c, herm (Hpk k r) (x - (2 : ℂ) • ∑ a, herm (Hpk k r) x (Bs a) • Bs a) (Bs c) =
      -herm (Hpk k r) x (Bs c) := by
    intro c
    rw [Formalism.FourierDecayAlt.P.SettingConstruction.herm_sub_left, Formalism.FourierDecayAlt.P.SettingConstruction.herm_smul_left, herm_proj hon x c]
    ring
  simp only [hP, neg_smul, Finset.sum_neg_distrib, smul_neg]
  abel
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
