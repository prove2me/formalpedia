-- Prove2me | Definitions.hex_0d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousThetaMatrixCoeffAlongSandwichStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousThetaMatrixCoeffAlongSandwichStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T20:36:17.202062+00:00
-- url     : https://prove2.me/theorems/0d00ce53-21f4-5850-8957-096805fa1c45
-- title:
--   Continuous Theta Matrix Coeff Along Sandwich Statement
-- statement:
--   Definitions and structural lemmas for Continuous Theta Matrix Coeff Along Sandwich Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousThetaMatrixCoeffAlongSandwichStatement.lean

import Mathlib
import Definitions.hex_8a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousThetaMatrixCoeffAlongSandwich
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


