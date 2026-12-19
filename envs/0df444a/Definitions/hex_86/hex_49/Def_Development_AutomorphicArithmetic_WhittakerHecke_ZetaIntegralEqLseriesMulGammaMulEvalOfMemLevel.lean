-- Prove2me | Definitions.hex_86.hex_49.Def_Development_AutomorphicArithmetic_WhittakerHecke_ZetaIntegralEqLseriesMulGammaMulEvalOfMemLevel
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ZetaIntegralEqLseriesMulGammaMulEvalOfMemLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:43:27.035329+00:00
-- url     : https://prove2.me/theorems/86493eb2-7341-5623-a7bd-e235eb0d6886
-- title:
--   Zeta Integral Eq Lseries Mul Gamma Mul Eval Of Mem Level
-- statement:
--   Definitions and structural lemmas for Zeta Integral Eq Lseries Mul Gamma Mul Eval Of Mem Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ZetaIntegralEqLseriesMulGammaMulEvalOfMemLevel.lean

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_RatIdeleAbsRealIdeleNatIdeleUnitIdeles
import Definitions.hex_64.hex_b9.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumCoprimeIntegralEqIdeleIntegral
import Definitions.hex_d6.hex_90.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsIdeleCorrectingLowerRightEntry
import Definitions.hex_5b.hex_ad.Def_Development_AutomorphicArithmetic_WhittakerHecke_BottomRowCongruenceIffIdeleCongruence
import Definitions.hex_73.hex_37.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleCongruenceConditionMulCongruenceUnitIff
import Definitions.hex_0d.hex_73.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralEvenPowerGaussianMulAbsRpow
import Definitions.hex_d0.hex_8d.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumCoprimeInvPowTwoMulEqLSeries
import Definitions.hex_a6.hex_ca.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleCongruenceArchIdeleMulFiniteNatIdele
import Definitions.hex_00.hex_fe.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsArchIdeleNatIdeleCongruenceUnitFactorizati
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder


