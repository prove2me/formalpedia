-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.frameInputs_unscale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:54:24.779356+00:00
-- url     : https://prove2.me/submissions/38c166b0-1b1d-4da6-ba02-8f6380577170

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
theorem _root_.solution {P : Type} [Fintype P] {κ : ℝ} {B : S3.MassData P} {rd g : ℝ} {r k f : ℕ} {Irat Ire : ℝ}
    (h : PN.FrameInputs B rd g r k f Irat Ire) : PN.FrameInputs (unscale κ B) rd g r k f (Irat * κ) (Ire * κ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · show (B.c0 * B.c0')⁻¹ * (B.IntC * κ) = 2 ^ (f * (r + 1)) * (Irat * κ)
    rw [← mul_assoc, h4]
    ring
  · rw [h5]
    ring
end Formalism.L2.SG.NGAnalytic
