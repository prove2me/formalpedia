-- Prove2me | Definitions.hex_5e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalBasisGaloisMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalBasisGaloisMapStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:35:08.093772+00:00
-- url     : https://prove2.me/theorems/5e9f9552-5127-5a7f-a638-512ae6771fb8
-- title:
--   Orthonormal Basis Galois Map Statement
-- statement:
--   Definitions and structural lemmas for Orthonormal Basis Galois Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthonormalBasisGaloisMapStatement.lean

import Mathlib
import Definitions.hex_db.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalBasisGaloisMap
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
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


