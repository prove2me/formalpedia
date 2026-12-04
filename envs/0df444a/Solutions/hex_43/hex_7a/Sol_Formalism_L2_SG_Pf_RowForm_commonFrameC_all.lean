-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.commonFrameC_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:29:10.242482+00:00
-- url     : https://prove2.me/submissions/e002c915-d532-4e91-8aa0-d0e356a07266

import Mathlib
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_a2.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ScalarAgreeRatCOfScalT
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Definitions.hex_9f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameSDecomp
import Definitions.hex_73.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameAll
import Theorems.hex_b3.hex_1f.Thm_Formalism_L2_SG_Pf_RowForm_vIndepLiftC_of_at
import Theorems.hex_72.hex_e0.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_liftAtSomeC_of
import Theorems.hex_1f.hex_cf.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_liftDecompC_of_atSome
import Theorems.hex_fd.hex_c8.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompL_liftGPosC_of
import Theorems.hex_c9.hex_95.Thm_Formalism_L2_SG_Pf_RowForm_commonDFrameC_of_exact
import Theorems.hex_c2.hex_65.Thm_Formalism_L2_SG_Pf_RowForm_commonDFrameExactC_of
import Theorems.hex_a8.hex_ed.Thm_Formalism_L2_SG_Pf_RowForm_commonFrameC_of
import Theorems.hex_22.hex_3b.Thm_Formalism_L2_SG_Pf_RowForm_dFrameMoveC_of
import Theorems.hex_1a.hex_9b.Thm_Formalism_L2_SG_Pf_RowForm_dFrameMoveHC_holds
import Theorems.hex_1c.hex_41.Thm_Formalism_L2_SG_Pf_RowForm_decompPhaseC_of
import Theorems.hex_6b.hex_77.Thm_Formalism_L2_SG_Pf_RowForm_irrelZeroC_of
import Theorems.hex_3c.hex_23.Thm_Formalism_L2_SG_Pf_RowForm_pairDFrameC_of
import Theorems.hex_2c.hex_93.Thm_Formalism_L2_SG_Pf_RowForm_ptValueC_of
import Theorems.hex_c2.hex_a2.Thm_Formalism_L2_SG_Pf_RowForm_sDecompC_holds
import Theorems.hex_2c.hex_aa.Thm_Formalism_L2_SG_Pf_RowForm_scalarAgreeC_of_scalT
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Formalism.L2.SG.Full.Full X)
  (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
  (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u))
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution
    (hAtS : ∀ t : Term D u u' (X.Fu u) (Y.what₂ u), t.G ≠ 0 → t.relevant → ∃ w, t.atPt w)
    (hTP : ∀ (t : Term D u u' (X.Fu u) (Y.what₂ u)) (w : Point D.host.E (D.R.rS + 1)), t.atPt w →
      TotPos (Gpt (D.mem u).A.T (D.mem u').A.T w))
    (hCU : Formalism.L2.SG.PairVal.CellPtUnique D u u' (X.Fu u) (Y.what₂ u))
    (hDF : DFrameAtS X u u' i0 i0' 1) (hPT : PhaseTieC X Y u u' κ) (hFT : FormTranspC X Y u u' vR νq κ)
    (hVA : VIndepAtC X u u' i0 i0' νq 1) (hSc : ScalTC X Y u u' κ) (hV : LemmaVLiftC X Y u u' κ)
    (hAt : AtPtRelevantC X Y u u') :
    CommonFrameC X Y u u' vR i0 i0' νq κ := by
  have hLD := RealDecompL.liftDecompC_of_atSome X Y u u' κ hAtS
  have hGP := RealDecompL.liftGPosC_of X Y u u' κ hAtS hTP
  have hP : PtValueC X Y u u' vR i0 i0' νq κ :=
    ptValueC_of X Y u u' vR i0 i0' νq κ (RealDecompL.liftAtSomeC_of X Y u u' κ hAtS) hCU
      (decompPhaseC_of X Y u u' κ hLD hPT) hDF hGP hFT
      (dFrameMoveC_of X u u' i0 i0' (sDecompC_holds X u) (sDecompC_holds X u') (dFrameMoveHC_holds X u u' i0 i0'))
  exact commonFrameC_of X Y u u' vR i0 i0' νq κ hP (vIndepLiftC_of_at X Y u u' vR i0 i0' νq κ hLD hGP hFT hVA)
    (commonDFrameC_of_exact X Y u u' vR i0 i0' νq κ (commonDFrameExactC_of X Y u u' vR i0 i0' νq κ hP
      (pairDFrameC_of X Y u u' i0 i0' κ (scalarAgreeC_of_scalT X Y u u' κ hSc))))
    (irrelZeroC_of X Y u u' vR i0 i0' νq κ hV hAt)
end Formalism.L2.SG.Pf.RowForm
