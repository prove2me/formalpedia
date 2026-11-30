-- Prove2me | Definitions.hex_e9.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_TBase
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_TBase
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:25:53.036533+00:00
-- url     : https://prove2.me/theorems/e98d4fc1-5a00-425d-adcc-3adf2fbca14c
-- title:
--   TBase
-- statement:
--   Definitions and structural lemmas for TBase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/TBase.lean

import Definitions.hex_81.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_UniformExportStatement
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_a5.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ExistsNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct


