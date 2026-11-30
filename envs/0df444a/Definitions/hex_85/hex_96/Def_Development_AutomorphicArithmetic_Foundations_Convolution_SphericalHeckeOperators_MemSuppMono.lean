-- Prove2me | Definitions.hex_85.hex_96.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_MemSuppMono
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_MemSuppMono
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:47:10.967149+00:00
-- url     : https://prove2.me/theorems/85969956-a67f-5ce9-bddc-79f27ef3c853
-- title:
--   Mem Supp Mono
-- statement:
--   Definitions and structural lemmas for Mem Supp Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/MemSuppMono.lean

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
noncomputable def UpperTheory.ConvolutionTheory.H.cof (n l : ℕ) (t : ℂ) : LaurentRing n :=
  ∏ p ∈ pairs n, ∑ k ∈ Finset.range l, varL p.1 ^ k * (t • varL p.2) ^ (l - 1 - k)


