-- Prove2me | Definitions.hex_0e.hex_b0.Def_Development_AutomorphicArithmetic_WhittakerHecke_EventuallyUnramifiedSatakeEigenOfMemCuspRep
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_EventuallyUnramifiedSatakeEigenOfMemCuspRep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:16:04.916048+00:00
-- url     : https://prove2.me/theorems/0eb0028f-b8bb-5aa2-ba39-06591507cc47
-- title:
--   Eventually Unramified Satake Eigen Of Mem Cusp Rep
-- statement:
--   Definitions and structural lemmas for Eventually Unramified Satake Eigen Of Mem Cusp Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EventuallyUnramifiedSatakeEigenOfMemCuspRep.lean

import Definitions.hex_ef.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_XgDefs
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_AeInt
import Definitions.hex_86.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_FixTr
import Definitions.hex_3f.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_GoodOfGoodAt
import Definitions.hex_e9.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_EigOfSat
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Xg
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder


