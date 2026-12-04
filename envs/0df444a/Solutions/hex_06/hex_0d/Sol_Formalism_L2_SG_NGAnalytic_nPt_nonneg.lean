-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.nPt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:51:06.679665+00:00
-- url     : https://prove2.me/submissions/ed7ca27d-6e7f-478b-a41a-60223f196fad

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {r : ℕ} (rd : ℝ) (hrd : 0 < rd) (k TT : ℕ)
    (γ : PN.Pts E r) : 0 ≤ Formalism.L2.SG.RowsConc.nPt rd k TT γ := by
  unfold Formalism.L2.SG.RowsConc.nPt
  refine Finset.prod_nonneg fun w _ => mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (w.1.nonneg _)) _)
    (Finset.prod_nonneg fun a _ => pow_nonneg (mul_nonneg (by positivity) (w.1.nonneg _)) _)
end Formalism.L2.SG.NGAnalytic
