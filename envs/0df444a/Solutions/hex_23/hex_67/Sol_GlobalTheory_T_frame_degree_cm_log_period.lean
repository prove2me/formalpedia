-- Prove2me | solution 1 for GlobalTheory.T.frame_degree_cm_log_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T21:41:36.044985+00:00
-- url     : https://prove2.me/submissions/0627ceec-c8a4-493a-a638-6a409950e9a3

import Mathlib
import Definitions.hex_8b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDegreeCmLogPeriod
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_af.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDegreeCmLogPeriodStatement
import Theorems.hex_40.hex_50.Thm_GlobalTheory_FlatCore_frameDeg_of_cmDiff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CMDiffSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E), GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ [NeZero H.d] (χ : DirichletCharacter ℂ H.d), GlobalTheory.IsKroneckerChar χ → ∀ (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ), Laws U x → FrameDeg U x (GlobalTheory.CM.logOm E χ).re := by
  first | exact @GlobalTheory.FlatCore.frameDeg_of_cmDiff | exact GlobalTheory.FlatCore.frameDeg_of_cmDiff | (intros; apply GlobalTheory.FlatCore.frameDeg_of_cmDiff <;> assumption)
end _root_.GlobalTheory.T
