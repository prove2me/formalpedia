-- Prove2me | Definitions.hex_12.hex_72.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_NormRam
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_NormRam
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:44:30.420483+00:00
-- url     : https://prove2.me/theorems/1272d163-d041-506a-8737-27919dacae77
-- title:
--   Norm Ram
-- statement:
--   Definitions and structural lemmas for Norm Ram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/NormRam.lean

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_RamDefs
import Definitions.hex_da.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NormRam
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
namespace UpperTheory.ConvolutionTheory.Sph
end UpperTheory.ConvolutionTheory.Sph


