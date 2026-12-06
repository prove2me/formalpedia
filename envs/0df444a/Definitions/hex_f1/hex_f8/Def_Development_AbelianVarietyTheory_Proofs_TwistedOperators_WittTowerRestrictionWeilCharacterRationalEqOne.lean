-- Prove2me | Definitions.hex_f1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionWeilCharacterRationalEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionWeilCharacterRationalEqOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:13:07.566207+00:00
-- url     : https://prove2.me/theorems/f1f8fac9-9252-5568-90e4-d36b7460e2b1
-- title:
--   Witt Tower Restriction Weil Character Rational Eq One
-- statement:
--   Definitions and structural lemmas for Witt Tower Restriction Weil Character Rational Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittTowerRestrictionWeilCharacterRationalEqOne.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_6f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergTermsPermutedRationalUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwistCharRat
local infixl:70 " ⬝ " => HMul.hMul
variable {D : D7}
end GlobalTheory.TwistCharRat
end


