-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.pTest_logSizeM_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:05:20.64757+00:00
-- url     : https://prove2.me/submissions/6828960e-767a-4db8-9b39-30281d12e244

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
import Theorems.hex_fb.hex_db.Thm_PositivityTheory_Rg_BcB_CG_pTest_gFin_finGL
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (x : GA E n) : logSizeM x.val ≤ pTestInfPart x + logSizeM (finGL E n (gFin x)).val := by
  have hB : ∀ w : HeightOneSpectrum (𝓞 E), (⨆ p : Fin n × Fin n, ‖cW w (x.val p.1 p.2)‖) =
      ⨆ p : Fin n × Fin n, ‖cW w ((finGL E n (gFin x)).val p.1 p.2)‖ := fun w => by
    congr 1; funext p
    show ‖pLoc E w ((gFin x).val p.1 p.2)‖ = ‖pLoc E w ((gFin (finGL E n (gFin x))).val p.1 p.2)‖
    rw [pTest_gFin_finGL]
  have h0 : 0 ≤ ∑ v, Real.posLog (⨆ p : Fin n × Fin n, ‖cV v ((finGL E n (gFin x)).val p.1 p.2)‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  unfold logSizeM pTestInfPart
  rw [finsum_congr fun w => congrArg Real.posLog (hB w)]
  linarith
end PositivityTheory.Rg.BcB.CG
