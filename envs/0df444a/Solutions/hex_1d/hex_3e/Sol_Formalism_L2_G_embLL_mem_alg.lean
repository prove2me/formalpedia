-- Prove2me | solution 1 for Formalism.L2.G.embLL_mem_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:25:12.99113+00:00
-- url     : https://prove2.me/submissions/134508f9-5d30-4899-af89-7ee2cc934191

import Definitions.hex_bb.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosCompatOfBase
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_d3.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G
theorem _root_.solution (D : D7) (z : D.what₂.LL) : D.what₂.embLL z ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff]
  exact (Algebra.IsAlgebraic.isAlgebraic z).algHom D.what₂.embLL.toRatAlgHom
end Formalism.L2.G
