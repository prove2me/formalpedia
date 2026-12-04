-- Prove2me | Definitions.hex_aa.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRegularCharacterLabelRootProduct
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRegularCharacterLabelRootProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:17.99531+00:00
-- url     : https://prove2.me/theorems/aa3baaae-cc9a-5c83-a957-e289a16d731e
-- title:
--   Exists Regular Character Label Root Product
-- statement:
--   Definitions and structural lemmas for Exists Regular Character Label Root Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRegularCharacterLabelRootProduct.lean

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
noncomputable section
namespace GlobalTheory.RegLabelChar
open Polynomial GlobalTheory.GLq
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.RegLabelChar
end


