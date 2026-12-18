-- Prove2me | Definitions.hex_df.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SplitLevelConjugates_FixSph
-- name    : Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SplitLevelConjugates_FixSph
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T10:10:30.871349+00:00
-- url     : https://prove2.me/theorems/dfc65530-b0a5-5bcd-b182-9769bdea25d4
-- title:
--   Fix Sph
-- statement:
--   Definitions and structural lemmas for Fix Sph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/SplitLevelConjugates/FixSph.lean

import Mathlib
import Definitions.hex_c5.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SplitLevelConjugates_IsPrincipalCongruenceAt
import Definitions.hex_fc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalOfHypOutside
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RecT GlobalTheory.HeightCounting
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


