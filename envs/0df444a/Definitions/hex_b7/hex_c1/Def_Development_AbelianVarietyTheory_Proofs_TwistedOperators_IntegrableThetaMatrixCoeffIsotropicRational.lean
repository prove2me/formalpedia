-- Prove2me | Definitions.hex_b7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableThetaMatrixCoeffIsotropicRational
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableThetaMatrixCoeffIsotropicRational
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:06:45.711188+00:00
-- url     : https://prove2.me/theorems/b7c1c385-2a06-5db2-8b4a-552ab1f3f72d
-- title:
--   Integrable Theta Matrix Coeff Isotropic Rational
-- statement:
--   Definitions and structural lemmas for Integrable Theta Matrix Coeff Isotropic Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableThetaMatrixCoeffIsotropicRational.lean

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_0d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousThetaMatrixCoeffAlongSandwichStatement
import Definitions.hex_dc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffEqZeroUnlessCharacterTrivialStatement
import Definitions.hex_50.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePartMemCompactOfIsotropicAnnihilatorStatement
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctionalStatement
import Definitions.hex_fb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RapidDecayAllRealCoordinatesOfFunctionalsStatement
import Definitions.hex_aa.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableAdelicMatrixRapidDecayCompactFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IsoMean
end GlobalTheory.IsoMean
end


