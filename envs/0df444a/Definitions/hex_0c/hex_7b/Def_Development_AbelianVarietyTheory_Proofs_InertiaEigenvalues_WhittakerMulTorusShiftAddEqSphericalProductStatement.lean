-- Prove2me | Definitions.hex_0c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerMulTorusShiftAddEqSphericalProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerMulTorusShiftAddEqSphericalProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:09:22.957477+00:00
-- url     : https://prove2.me/theorems/0c7baaee-f369-53ae-a2e5-dddb4544d6bd
-- title:
--   Whittaker Mul Torus Shift Add Eq Spherical Product Statement
-- statement:
--   Definitions and structural lemmas for Whittaker Mul Torus Shift Add Eq Spherical Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerMulTorusShiftAddEqSphericalProductStatement.lean

import Mathlib
import Definitions.hex_af.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerMulTorusShiftAddEqSphericalProduct
import Mathlib
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun
open scoped Classical


