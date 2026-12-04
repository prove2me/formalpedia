-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.FR.normSq_det_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:08.359346+00:00
-- url     : https://prove2.me/submissions/7c8c4667-f253-4343-81a3-8f46c199971e

import Mathlib
import Definitions.hex_d0.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameRow
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_27.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PjFrameRow
import Theorems.hex_13.hex_b2.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_gram_M
import Theorems.hex_ae.hex_d3.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_det_Gu
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_Tw_pos
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.FR
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal.JX
  Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.FR
theorem _root_.solution (u w v) : Complex.normSq (Mco X u w v).det = Tw w / Tw u := by
  have h := congrArg Matrix.det (gram_M X u w v)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, det_Gu, det_Gu] at h
  have hT : (0 : ℝ) < Tw u := ProductExactness.Tw_pos u
  have e : (Complex.normSq (Mco X u w v).det : ℂ) = star (Mco X u w v).det * (Mco X u w v).det := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have h2 : (Complex.normSq (Mco X u w v).det : ℂ) * (Tw u : ℂ) = (Tw w : ℂ) := by
    rw [e]; linear_combination (-1 : ℂ) * h
  have h3 : Complex.normSq (Mco X u w v).det * Tw u = Tw w := by exact_mod_cast h2
  field_simp
  linarith
end Formalism.L2.SG.Pf.NcReal.JX.FR
