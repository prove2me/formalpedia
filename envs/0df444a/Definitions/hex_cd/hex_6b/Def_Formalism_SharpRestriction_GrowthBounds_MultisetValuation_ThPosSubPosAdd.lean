-- Prove2me | Definitions.hex_cd.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThPosSubPosAdd
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThPosSubPosAdd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:59:55.512054+00:00
-- url     : https://prove2.me/theorems/cd6b3665-54dc-5a83-84e4-9f1d89b36d19
-- title:
--   Th Pos Sub Pos Add
-- statement:
--   Definitions and structural lemmas for Th Pos Sub Pos Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThPosSubPosAdd.lean

import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
import Definitions.hex_8d.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremSFromKOneOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
section CgCalc
variable {ι K : Type} [Field K] (R : Subring K) (pp : K)
def Cg (f g : MvPowerSeries ι K) : Prop := ∃ Y : MvPowerSeries ι K, IntR R Y ∧ f = g + MvPowerSeries.C pp * Y
variable {R pp}
end CgCalc
section Pos
end Pos
end Formalism.MainNotions.FormalGroupSystem.Pf


