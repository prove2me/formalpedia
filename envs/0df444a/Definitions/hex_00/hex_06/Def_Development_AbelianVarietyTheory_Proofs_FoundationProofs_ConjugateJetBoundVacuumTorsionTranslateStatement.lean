-- Prove2me | Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateJetBoundVacuumTorsionTranslateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateJetBoundVacuumTorsionTranslateStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:26.275277+00:00
-- url     : https://prove2.me/theorems/0006fdfd-49a2-5be1-819b-ddb603539312
-- title:
--   Conjugate Jet Bound Vacuum Torsion Translate Statement
-- statement:
--   Definitions and structural lemmas for Conjugate Jet Bound Vacuum Torsion Translate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConjugateJetBoundVacuumTorsionTranslateStatement.lean

import Mathlib
import Definitions.hex_4c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateJetBoundVacuumTorsionTranslate
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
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


