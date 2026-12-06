-- Prove2me | Definitions.hex_e5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedDiagonalIntegralLinearFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedDiagonalIntegralLinearFormStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T18:51:30.796353+00:00
-- url     : https://prove2.me/theorems/e5dd3e6f-874a-536f-bab7-4395e7a5960c
-- title:
--   Exists Admitted Diagonal Integral Linear Form Statement
-- statement:
--   Definitions and structural lemmas for Exists Admitted Diagonal Integral Linear Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdmittedDiagonalIntegralLinearFormStatement.lean

import Mathlib
import Definitions.hex_7a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedDiagonalIntegralLinearForm
import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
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


