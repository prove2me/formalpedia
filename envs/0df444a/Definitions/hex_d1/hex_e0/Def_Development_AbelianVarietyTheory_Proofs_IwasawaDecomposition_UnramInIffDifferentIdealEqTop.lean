-- Prove2me | Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:09.122769+00:00
-- url     : https://prove2.me/theorems/d1e04b88-669b-531d-8796-819dbf55b96c
-- title:
--   Unram In Iff Different Ideal Eq Top
-- statement:
--   Definitions and structural lemmas for Unram In Iff Different Ideal Eq Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnramInIffDifferentIdealEqTop.lean

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.NT
namespace GlobalTheory.UnramDiscr
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
end GlobalTheory.UnramDiscr


