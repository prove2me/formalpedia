-- Prove2me | Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankResidueBasisMatrixSuccOfAdjoinVectorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankResidueBasisMatrixSuccOfAdjoinVectorStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:08:45.360992+00:00
-- url     : https://prove2.me/theorems/62c4e254-cab0-54a3-a71f-6ea221598802
-- title:
--   Rank Residue Basis Matrix Succ Of Adjoin Vector Statement
-- statement:
--   Definitions and structural lemmas for Rank Residue Basis Matrix Succ Of Adjoin Vector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankResidueBasisMatrixSuccOfAdjoinVectorStatement.lean

import Mathlib
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankResidueBasisMatrixSuccOfAdjoinVector
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open Matrix


