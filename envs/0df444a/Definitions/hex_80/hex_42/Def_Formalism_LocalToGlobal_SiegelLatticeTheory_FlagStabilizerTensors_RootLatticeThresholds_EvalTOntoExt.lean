-- Prove2me | Definitions.hex_80.hex_42.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoExt
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoExt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:10.226255+00:00
-- url     : https://prove2.me/theorems/8042c32b-cab7-5aed-9773-8c60f43186cf
-- title:
--   Eval TOnto Ext
-- statement:
--   Definitions and structural lemmas for Eval TOnto Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EvalTOntoExt.lean

import Mathlib
import Definitions.hex_8d.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoRep
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.RowDict Formalism.MainNotions.LeviCoordinates Formalism.L2.Theta
namespace Formalism.L2.SG.EvalTOntoExt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
abbrev NN : Set X.B.I.GA := rr_N (rr_GF X.B.I) X.B.fund
open Classical in

def ext0 (f : L2X X) (y : X.B.I.GA) : ℂ :=
  if y ∈ NN X then 0 else (f : X.B.I.GA → ℂ) (rr_rep X.B.I.GFset X.B.fund y)
end Formalism.L2.SG.EvalTOntoExt
end


