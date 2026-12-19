-- Prove2me | Definitions.hex_5a.hex_15.Def_Development_AutomorphicArithmetic_AdelicGluing_FactorizableFinprodEqAwayFinprodMulLocalFactor
-- name    : Development_AutomorphicArithmetic_AdelicGluing_FactorizableFinprodEqAwayFinprodMulLocalFactor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:48:16.799166+00:00
-- url     : https://prove2.me/theorems/5a150a88-d388-5d6c-bb25-ed889b7b46cd
-- title:
--   Factorizable Finprod Eq Away Finprod Mul Local Factor
-- statement:
--   Definitions and structural lemmas for Factorizable Finprod Eq Away Finprod Mul Local Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/FactorizableFinprodEqAwayFinprodMulLocalFactor.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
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


