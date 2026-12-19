-- Prove2me | Definitions.hex_6b.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_HomogMonomial
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_HomogMonomial
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:44:02.453089+00:00
-- url     : https://prove2.me/theorems/6bd69f43-fe67-5e39-bc9c-c29a1dba079b
-- title:
--   Homog Monomial
-- statement:
--   Definitions and structural lemmas for Homog Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/HomogMonomial.lean

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_97.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingleAlt
import Definitions.hex_3f.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AevalSingleZero
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
open PositivityTheory.Rg.Fx
noncomputable def cm {κ R R' : Type} [CommRing R] [CommRing R'] (φ : R → R') (P : MvPolynomial κ R) :
    MvPolynomial κ R' := ∑ β ∈ P.support, monomial β (φ (P.coeff β))
noncomputable def sb {κ κ' R T : Type} [CommRing R] [CommRing T] (h : κ → MvPolynomial κ' ℂ) (a : ℂ →+* T)
    (ψ : R →+* T) : MvPolynomial κ R →+* MvPolynomial κ' T :=
  eval₂Hom (C.comp ψ) fun x => map a (h x)


