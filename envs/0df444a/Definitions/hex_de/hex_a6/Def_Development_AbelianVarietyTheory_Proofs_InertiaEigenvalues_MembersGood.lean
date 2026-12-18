-- Prove2me | Definitions.hex_de.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MembersGood
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MembersGood
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T09:24:54.582556+00:00
-- url     : https://prove2.me/theorems/dea69630-2433-5d72-a0ef-150231387e86
-- title:
--   Members Good
-- statement:
--   Definitions and structural lemmas for Members Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MembersGood.lean

import Mathlib
import Definitions.hex_a2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfMemSupport
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaAndZelevinskyPolynomialRing
import Definitions.hex_fc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalOfHypOutside
import Definitions.hex_86.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMemKOneOfSame
import Definitions.hex_40.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToralOfIsSubquotient
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceUnderFixedSplitPlace
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicEquiv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain
open ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.RecT GlobalTheory.HeightCounting
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.AVGood
end GlobalTheory.AVGood


