-- Prove2me | Definitions.hex_cd.hex_72.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAndCoeffEqConvolu
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAndCoeffEqConvolu
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:35:56.403513+00:00
-- url     : https://prove2.me/theorems/cd728718-1775-55be-8d40-9250fc289fbe
-- title:
--   Exists Whittaker Hecke Eigenvalues And Coeff Eq Convolu
-- statement:
--   Definitions and structural lemmas for Exists Whittaker Hecke Eigenvalues And Coeff Eq Convolu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsWhittakerHeckeEigenvaluesAndCoeffEqConvolu.lean

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_ad.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerFunctionContinuousBoundedEquivariant
import Definitions.hex_e0.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_InertOrSplitOfGoodDeltaRat
import Definitions.hex_99.hex_f6.Def_Development_AutomorphicArithmetic_WhittakerHecke_HeightOneSpectrumRatCorrespondPrimes
import Definitions.hex_28.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleOfNatMulAndPrimePow
import Definitions.hex_3b.hex_ac.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsMultiplicativeOfPrimePowerValues
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicArithmetic_WhittakerHecke_KAtDiagIdeleOfNatMulRotationOfNotDvd
import Definitions.hex_2d.hex_86.Def_Development_AutomorphicArithmetic_WhittakerHecke_EqConvolutionSquareIndicatorOfEulerFactors
import Definitions.hex_65.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAtInertPlace
import Definitions.hex_c1.hex_95.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAtSplitPlace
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


