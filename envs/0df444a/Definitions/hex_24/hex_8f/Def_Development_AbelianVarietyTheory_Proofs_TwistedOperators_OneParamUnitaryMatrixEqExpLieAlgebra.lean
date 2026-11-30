-- Prove2me | Definitions.hex_24.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamUnitaryMatrixEqExpLieAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamUnitaryMatrixEqExpLieAlgebra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:15:39.729051+00:00
-- url     : https://prove2.me/theorems/248f1217-afc3-5e0e-9522-bb3ba29c6758
-- title:
--   One Param Unitary Matrix Eq Exp Lie Algebra
-- statement:
--   Definitions and structural lemmas for One Param Unitary Matrix Eq Exp Lie Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParamUnitaryMatrixEqExpLieAlgebra.lean

import Mathlib
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace GlobalTheory.OneParamUnitary
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end GlobalTheory.OneParamUnitary


