-- Prove2me | Definitions.hex_d9.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_ToPolyX
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_ToPolyX
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:21.012242+00:00
-- url     : https://prove2.me/theorems/d97e8b28-a32b-5e32-b98e-7dd8e0a1202b
-- title:
--   To Poly X
-- statement:
--   Definitions and structural lemmas for To Poly X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/ToPolyX.lean

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
import Definitions.hex_ae.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowValAdd
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvectorSmallSubFiniteEigenApproxInequalityStatement
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicFormWeightLevelSmoothAtPlaceStatement
import Definitions.hex_ab.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAutomorphicOfWeightOfNonzeroFixedFinPartFormStatement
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open MeasureTheory GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen


