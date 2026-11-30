-- Prove2me | Definitions.hex_f9.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalExt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalExt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:34:25.020002+00:00
-- url     : https://prove2.me/theorems/f94b14cb-e6a1-53c1-a33f-a812d237e5c1
-- title:
--   Gal Ext
-- statement:
--   Definitions and structural lemmas for Gal Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/GalExt.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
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


