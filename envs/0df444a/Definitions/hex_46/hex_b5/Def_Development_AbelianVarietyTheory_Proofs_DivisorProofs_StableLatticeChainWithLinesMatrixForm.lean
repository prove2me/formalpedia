-- Prove2me | Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeChainWithLinesMatrixForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeChainWithLinesMatrixForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:30:22.553128+00:00
-- url     : https://prove2.me/theorems/46b5e0ba-c613-582e-aa1b-9ff21254fc69
-- title:
--   Stable Lattice Chain With Lines Matrix Form
-- statement:
--   Definitions and structural lemmas for Stable Lattice Chain With Lines Matrix Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableLatticeChainWithLinesMatrixForm.lean

import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_61.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareMatrixImageSubmoduleContainsUniformiStatement
import Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankResidueBasisMatrixSuccOfAdjoinVectorStatement
import Definitions.hex_1c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixFibreProductStableLatticeChainLineStatement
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
set_option autoImplicit false
namespace GlobalTheory.WachChain
end GlobalTheory.WachChain


