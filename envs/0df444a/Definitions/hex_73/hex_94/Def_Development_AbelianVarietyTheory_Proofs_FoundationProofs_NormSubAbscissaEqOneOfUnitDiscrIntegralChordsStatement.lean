-- Prove2me | Definitions.hex_73.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChordsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChordsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:26.430054+00:00
-- url     : https://prove2.me/theorems/73949e2f-13cf-590c-92e1-3fd97c339baf
-- title:
--   Norm Sub Abscissa Eq One Of Unit Discr Integral Chords Statement
-- statement:
--   Definitions and structural lemmas for Norm Sub Abscissa Eq One Of Unit Discr Integral Chords Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubAbscissaEqOneOfUnitDiscrIntegralChordsStatement.lean

import Mathlib
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChords
import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators


