-- Prove2me | Definitions.hex_98.hex_07.Def_Development_AutomorphicArithmetic_AdelicGluing_RhoFCompOfinOfLeftInvariant
-- name    : Development_AutomorphicArithmetic_AdelicGluing_RhoFCompOfinOfLeftInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:47:36.980439+00:00
-- url     : https://prove2.me/theorems/98079ab8-85db-5712-b5fb-6ceccc09b678
-- title:
--   Rho FComp Ofin Of Left Invariant
-- statement:
--   Definitions and structural lemmas for Rho FComp Ofin Of Left Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/RhoFCompOfinOfLeftInvariant.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped ComplexConjugate


