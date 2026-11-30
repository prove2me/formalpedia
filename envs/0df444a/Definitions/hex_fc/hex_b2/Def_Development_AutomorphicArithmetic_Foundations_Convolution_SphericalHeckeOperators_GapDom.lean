-- Prove2me | Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_GapDom
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_GapDom
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:47:36.660697+00:00
-- url     : https://prove2.me/theorems/fcb2e694-44fe-54ad-aaa4-264ae8946d2d
-- title:
--   Gap Dom
-- statement:
--   Definitions and structural lemmas for Gap Dom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/GapDom.lean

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
def Bd {n : ℕ} (T : Finset (Fin n × Fin n)) (e : Fin n → ℤ) : Prop :=
  ∀ j, 0 ≤ e j ∧ e j ≤ ((T.filter fun p => p.1 = j ∨ p.2 = j).card : ℤ)


