-- Prove2me | Definitions.hex_56.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHalfInvariantFormIsotropicAverageNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHalfInvariantFormIsotropicAverageNeZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:05:02.531038+00:00
-- url     : https://prove2.me/theorems/5678a4e1-4fab-5f1b-9514-331c6466d7b8
-- title:
--   Exists Half Invariant Form Isotropic Average Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Half Invariant Form Isotropic Average Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHalfInvariantFormIsotropicAverageNeZero.lean

import Mathlib
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfSymplZeroRight
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionComplementTranslatesLocallyConstStatement
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticRestrictionIsotropicPartEqPairingStatement
import Definitions.hex_85.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierUniquenessOfOpenSubgroupStatement
import Definitions.hex_65.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenSubgroupHalfCharactersSeparateStatement
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HalfAverage
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
variable {D : D7}
end GlobalTheory.HalfAverage


