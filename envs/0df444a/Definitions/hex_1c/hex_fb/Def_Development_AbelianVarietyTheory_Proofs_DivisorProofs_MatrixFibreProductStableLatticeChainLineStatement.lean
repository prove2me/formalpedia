-- Prove2me | Definitions.hex_1c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFibreProductStableLatticeChainLineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFibreProductStableLatticeChainLineStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:41:52.647478+00:00
-- url     : https://prove2.me/theorems/1cfb9bcf-bec9-5105-b6dd-6d7aa7d74596
-- title:
--   Matrix Fibre Product Stable Lattice Chain Line Statement
-- statement:
--   Definitions and structural lemmas for Matrix Fibre Product Stable Lattice Chain Line Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixFibreProductStableLatticeChainLineStatement.lean

import Mathlib
import Definitions.hex_02.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFibreProductStableLatticeChainLine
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


