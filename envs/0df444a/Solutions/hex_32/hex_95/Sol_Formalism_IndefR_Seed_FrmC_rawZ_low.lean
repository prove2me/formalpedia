-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.rawZ_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:47:47.022359+00:00
-- url     : https://prove2.me/submissions/549f5c69-2598-48a3-bb27-6c2df26ace54

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_8a.hex_e4.Thm_Formalism_IndefR_Seed_FrmC_sv_low
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (n a c : ℕ) (neg : Fin n → Bool) (hn : n = a + c) (hneg : ∀ x : Fin n, neg x = decide (a + c / 2 ≤ (x : ℕ)))
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (pz : E) (x : Fin n) (hx : (x : ℕ) < a) : rawZ n a c pz x = 0 :=
  sv_low n a (ixZ a c) (by unfold ixZ; omega) _ x hx
end Formalism.IndefR.Seed.FrmC
