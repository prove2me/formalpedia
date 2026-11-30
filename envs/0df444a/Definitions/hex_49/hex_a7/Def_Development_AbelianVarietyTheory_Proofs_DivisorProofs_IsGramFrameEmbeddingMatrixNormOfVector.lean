-- Prove2me | Definitions.hex_49.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramFrameEmbeddingMatrixNormOfVector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramFrameEmbeddingMatrixNormOfVector
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T23:17:29.665311+00:00
-- url     : https://prove2.me/theorems/49a7d85d-5dbf-5539-8e50-1ad914d6ccbc
-- title:
--   Is Gram Frame Embedding Matrix Norm Of Vector
-- statement:
--   Definitions and structural lemmas for Is Gram Frame Embedding Matrix Norm Of Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGramFrameEmbeddingMatrixNormOfVector.lean

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
namespace GlobalTheory.DefPt
end GlobalTheory.DefPt


