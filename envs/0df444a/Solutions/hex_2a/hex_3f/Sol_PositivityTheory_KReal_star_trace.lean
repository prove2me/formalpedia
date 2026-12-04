-- Prove2me | solution 1 for PositivityTheory.KReal.star_trace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:22:01.006946+00:00
-- url     : https://prove2.me/submissions/1d54cc9d-ecb2-414b-8334-799966178b74

import Definitions.hex_d9.hex_70.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreRoot
import Definitions.hex_93.hex_a9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSupp
import Definitions.hex_66.hex_c8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreStar
import Theorems.hex_df.hex_26.Thm_PositivityTheory_KReal_GoodSideLattices_sd_trace_Eab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
theorem _root_.solution {r s : ℕ} (a b : Ix r s) : (Eab a b).trace = if a = b then 1 else 0 := by
  first
  | exact (PositivityTheory.KReal.GoodSideLattices.sd_trace_Eab a b)
  | (intros; exact (PositivityTheory.KReal.GoodSideLattices.sd_trace_Eab a b))
  | (apply PositivityTheory.KReal.GoodSideLattices.sd_trace_Eab <;> first | assumption | infer_instance)
