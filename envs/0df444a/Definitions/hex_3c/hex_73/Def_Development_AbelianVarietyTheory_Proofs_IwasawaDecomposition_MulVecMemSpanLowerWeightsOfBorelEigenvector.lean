-- Prove2me | Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemSpanLowerWeightsOfBorelEigenvector
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemSpanLowerWeightsOfBorelEigenvector
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T13:16:08.155985+00:00
-- url     : https://prove2.me/theorems/3c73e3cd-186e-4f58-b835-ad957832619d
-- title:
--   Mul Vec Mem Span Lower Weights Of Borel Eigenvector
-- statement:
--   Definitions and structural lemmas for Mul Vec Mem Span Lower Weights Of Borel Eigenvector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulVecMemSpanLowerWeightsOfBorelEigenvector.lean

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_68.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTransvectionMulVecMemSpanWeightVectorsDominStatement
import Definitions.hex_06.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTriangularGLComplexInductionStatement
import Definitions.hex_99.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLUDecompositionOfLeadingMinorsNeZeroStatement
import Definitions.hex_25.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteShiftsVanishingLeadingMinorStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyRepMulVecMemOfCofiniteScalarShiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
namespace GlobalTheory.AlgWtHW
end GlobalTheory.AlgWtHW


