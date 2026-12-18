-- Prove2me | Definitions.hex_6a.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_TracePartialCharpolySingle
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_TracePartialCharpolySingle
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T10:50:29.602895+00:00
-- url     : https://prove2.me/theorems/6aa9db8d-4880-55ed-b471-018b1bea8ae6
-- title:
--   Trace Partial Charpoly Single
-- statement:
--   Definitions and structural lemmas for Trace Partial Charpoly Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/TracePartialCharpolySingle.lean

import Definitions.hex_41.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdinaryHeckeAlgebraIntegral
import Definitions.hex_ee.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DTrCoeff
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.Lev UpperTheory.V.AlgebraTools UpperTheory.V.Th
open scoped TensorProduct


