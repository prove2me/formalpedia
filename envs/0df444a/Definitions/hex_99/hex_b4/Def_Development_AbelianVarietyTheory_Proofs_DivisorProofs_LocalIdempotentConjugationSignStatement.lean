-- Prove2me | Definitions.hex_99.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentConjugationSignStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentConjugationSignStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:44:44.443282+00:00
-- url     : https://prove2.me/theorems/99b4e385-7dc2-5c10-b63e-1a1ae8a9942d
-- title:
--   Local Idempotent Conjugation Sign Statement
-- statement:
--   Definitions and structural lemmas for Local Idempotent Conjugation Sign Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIdempotentConjugationSignStatement.lean

import Mathlib
import Definitions.hex_57.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentConjugationSign
import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


