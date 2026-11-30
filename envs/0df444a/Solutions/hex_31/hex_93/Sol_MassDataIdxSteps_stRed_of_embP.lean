-- Prove2me | solution 1 for MassDataIdxSteps.stRed_of_embP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:20:48.341137+00:00
-- url     : https://prove2.me/submissions/846094c0-4350-470b-92c4-ad2d46a77224

import Mathlib
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
import Definitions.hex_6e.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllHolds
import Theorems.hex_68.hex_2a.Thm_MassDataIdxSteps_latBasisAll_holds
import Theorems.hex_0d.hex_34.Thm_MassDataIdxSteps_stRed_of_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.L2.SG.TypedSets Formalism.BasicNotions Formalism.L2.SG.HidaSetting
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (p : TypX X) (hE : EmbP X p) : StRed X p :=
  stRed_of_emb X p hE (latBasisAll_holds X p)
end MassDataIdxSteps
