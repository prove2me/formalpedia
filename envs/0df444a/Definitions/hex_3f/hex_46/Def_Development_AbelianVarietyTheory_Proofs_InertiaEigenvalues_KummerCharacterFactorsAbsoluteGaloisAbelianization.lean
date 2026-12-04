-- Prove2me | Definitions.hex_3f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerCharacterFactorsAbsoluteGaloisAbelianization
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerCharacterFactorsAbsoluteGaloisAbelianization
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:13:05.921011+00:00
-- url     : https://prove2.me/theorems/3f462aa4-40ac-5b45-be4a-6a3b384f3a53
-- title:
--   Kummer Character Factors Absolute Galois Abelianization
-- statement:
--   Definitions and structural lemmas for Kummer Character Factors Absolute Galois Abelianization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KummerCharacterFactorsAbsoluteGaloisAbelianization.lean

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
namespace GlobalTheory.KummerAb
end GlobalTheory.KummerAb


