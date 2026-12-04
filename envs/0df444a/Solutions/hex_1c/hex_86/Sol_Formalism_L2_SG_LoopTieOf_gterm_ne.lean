-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.gterm_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:44:12.62969+00:00
-- url     : https://prove2.me/submissions/2473dc35-ab96-4ae5-a30c-1fbf7897ebf4

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution {u u' : D.what₂.Word} (t : D.s.Term u u') (s : TT Y u u') (e : hI.eT u u' t = s.toTerm)
    (hs : s.G ≠ 0) : D.s.Gterm t ≠ 0 := by
  rw [hI.Gterm, e]
  intro h0
  apply hs
  have := congrArg Subtype.val h0
  exact this
end Formalism.L2.SG.LoopTieOf
