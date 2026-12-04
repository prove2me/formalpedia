-- Prove2me | Definitions.hex_14.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_EllipticCentralizerQuotientCompact
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_EllipticCentralizerQuotientCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:29:18.545053+00:00
-- url     : https://prove2.me/theorems/14e313de-aedb-580e-afed-36ba1f198e96
-- title:
--   Elliptic Centralizer Quotient Compact
-- statement:
--   Definitions and structural lemmas for Elliptic Centralizer Quotient Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/EllipticCentralizerQuotientCompact.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open NumberField IsDedekindDomain Matrix Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
open PositivityTheory.Rg.Tf.Core
open scoped NumberField.AdeleRing Pointwise
def krylovMatrixOfRowVector {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun k => x ᵥ* M ^ (k : ℕ)


