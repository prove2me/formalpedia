-- Prove2me | Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesScaledEqOrthonormalBasisSeriesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesScaledEqOrthonormalBasisSeriesStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:05:13.603025+00:00
-- url     : https://prove2.me/theorems/b55834e7-5a8e-5e72-8b2c-14d71f21b67c
-- title:
--   Standard Series Scaled Eq Orthonormal Basis Series Statement
-- statement:
--   Definitions and structural lemmas for Standard Series Scaled Eq Orthonormal Basis Series Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardSeriesScaledEqOrthonormalBasisSeriesStatement.lean

import Mathlib
import Definitions.hex_ea.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesScaledEqOrthonormalBasisSeries
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)


