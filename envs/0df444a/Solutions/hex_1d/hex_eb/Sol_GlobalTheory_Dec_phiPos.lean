-- Prove2me | solution 1 for GlobalTheory.Dec.phiPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:18.022408+00:00
-- url     : https://prove2.me/submissions/c34312d4-33c1-41bc-b8bc-51309432903e

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_50.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiPositiveDefiniteCholeskyFormula
import Theorems.hex_78.hex_0f.Thm_GlobalTheory_Dec_phiPos_of_phiTri
import Theorems.hex_75.hex_9a.Thm_GlobalTheory_PhiTriangular_phiTri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Dec
namespace GlobalTheory.Dec
theorem _root_.solution : PhiPos := phiPos_of_phiTri GlobalTheory.PhiTriangular.phiTri
end GlobalTheory.Dec
