-- Prove2me | Definitions.hex_4b.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmHasse
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmHasse
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:18.64113+00:00
-- url     : https://prove2.me/theorems/4bdb3b13-e097-5d41-8105-417f616bc9b8
-- title:
--   Nm Hasse
-- statement:
--   Definitions and structural lemmas for Nm Hasse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/NmHasse.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_ab.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RootMapRoot
import Definitions.hex_21.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_HasseEt
import Definitions.hex_91.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalField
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


