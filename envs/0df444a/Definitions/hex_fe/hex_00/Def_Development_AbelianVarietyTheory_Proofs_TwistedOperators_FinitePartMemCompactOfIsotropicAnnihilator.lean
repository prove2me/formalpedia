-- Prove2me | Definitions.hex_fe.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePartMemCompactOfIsotropicAnnihilator
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePartMemCompactOfIsotropicAnnihilator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T22:48:58.242241+00:00
-- url     : https://prove2.me/theorems/fe007138-7c45-5706-b4de-451003ec106c
-- title:
--   Finite Part Mem Compact Of Isotropic Annihilator
-- statement:
--   Definitions and structural lemmas for Finite Part Mem Compact Of Isotropic Annihilator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinitePartMemCompactOfIsotropicAnnihilator.lean

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_15.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactAnnihilatorFiniteAdelesStdCharStatement
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePartEqSumTraceTraceDualBasisStatement
import Definitions.hex_2b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalTestMatrixIsolatesEntryStatement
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
namespace GlobalTheory.IsoMeanAnnih
end GlobalTheory.IsoMeanAnnih


