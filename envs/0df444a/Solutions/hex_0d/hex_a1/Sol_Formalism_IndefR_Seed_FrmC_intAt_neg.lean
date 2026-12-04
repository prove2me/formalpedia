-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.intAt_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:43:50.399653+00:00
-- url     : https://prove2.me/submissions/f829cbcf-f8b6-43b3-82bc-b9d185af51cc

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_6f.hex_99.Thm_Formalism_IndefR_Seed_FrmC_intAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (PP : HeightOneSpectrum (𝓞 E)) {x : E} (hx : IntAt PP x) : IntAt PP (-x) := by
  rw [intAt_iff] at hx ⊢; exact Subring.neg_mem _ hx
end Formalism.IndefR.Seed.FrmC
