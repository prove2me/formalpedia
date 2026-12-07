-- Prove2me | Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilCompatibleOfSameSplittingCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilCompatibleOfSameSplittingCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:23:28.457255+00:00
-- url     : https://prove2.me/theorems/c75b9b1b-bf1a-5c77-816d-8ebe14c6fb91
-- title:
--   Weil Compatible Of Same Splitting Character
-- statement:
--   Definitions and structural lemmas for Weil Compatible Of Same Splitting Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilCompatibleOfSameSplittingCharacter.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionIntertwinesWeilUpToCharacterStatement
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_1e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousWittTowerRestrictionWeilCharacterStatement
import Definitions.hex_6e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionWeilCharacterRationalEqOneStatement
import Definitions.hex_08.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionWeilDataTwistCharacterTrivialSplitPlaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SameCharCompat
end GlobalTheory.SameCharCompat


