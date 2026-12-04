-- Prove2me | Definitions.hex_c7.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_OrbZero
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_OrbZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:08:42.04237+00:00
-- url     : https://prove2.me/theorems/c707c21c-8e50-5519-8b75-540394a5177f
-- title:
--   Orb Zero
-- statement:
--   Definitions and structural lemmas for Orb Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/OrbitNormCounting/OrbZero.lean

import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct


