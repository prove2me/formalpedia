-- Prove2me | Definitions.hex_b9.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_SphConjAlt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_SphConjAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T03:11:07.994028+00:00
-- url     : https://prove2.me/theorems/b97f8f35-b439-56ad-aa29-3113745557c5
-- title:
--   Sph Conj Alt
-- statement:
--   Definitions and structural lemmas for Sph Conj Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/SphConjAlt.lean

import Mathlib
import Definitions.hex_7e.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_SphConj
import Definitions.hex_12.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Places
import Definitions.hex_8d.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistPerm
import Definitions.hex_b0.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_FinSplit
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_1e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwUnitary
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1
namespace UpperTheory.ConvolutionTheory.Sph
end UpperTheory.ConvolutionTheory.Sph


