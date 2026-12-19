-- Prove2me | Definitions.hex_b8.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_StrongOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_StrongOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T03:05:49.488196+00:00
-- url     : https://prove2.me/theorems/b84ffa8b-4f51-598c-a9f8-2a57253456ad
-- title:
--   Strong Of
-- statement:
--   Definitions and structural lemmas for Strong Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LiftFactorization/StrongOf.lean

import Mathlib
import Definitions.hex_8b.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LiftFactorization_RamLiftOf
import Definitions.hex_12.hex_72.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_NormRam
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSatFamOfIsDiscrete
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp GlobalTheory.GalCut GlobalTheory.RealGal GlobalTheory.UnitaryBC UpperTheory.V.Published UpperTheory.Gal.UnramifiedFromSplittingCriterion UpperTheory.ConvolutionTheory.Sph


