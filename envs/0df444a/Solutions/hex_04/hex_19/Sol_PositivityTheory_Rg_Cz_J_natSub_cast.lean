-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.natSub_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:07:25.053486+00:00
-- url     : https://prove2.me/submissions/116d0686-a49e-47df-8029-551d1204d657

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_05.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsCentralCharacter
import Definitions.hex_2e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfValTwoEqCvalR
import Definitions.hex_85.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_GelfandValueOne_CasVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution {n : ℕ} (k : Fin n) : ((n - 1 - (k : ℕ) : ℕ) : ℂ) = (n : ℂ) - 1 - ((k : ℕ) : ℂ) := by
  have h' : (n - 1 - (k : ℕ) : ℕ) + (k : ℕ) + 1 = n := by omega
  have := congrArg (Nat.cast (R := ℂ)) h'
  push_cast at this
  linear_combination this
end PositivityTheory.Rg.Cz.J
