-- Prove2me | Definitions.hex_f8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesCharRepModPowLeOfDuality
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesCharRepModPowLeOfDuality
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:53:21.48718+00:00
-- url     : https://prove2.me/theorems/f839dc10-5014-4abf-a075-c947f800cfab
-- title:
--   Card Cocycles Char Rep Mod Pow Le Of Duality
-- statement:
--   Definitions and structural lemmas for Card Cocycles Char Rep Mod Pow Le Of Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCocyclesCharRepModPowLeOfDuality.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCardAddMonoidHomZmodLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift ReciprocityTheory.Gal
namespace GlobalTheory.Cyc.CocycleCount
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G]
end GlobalTheory.Cyc.CocycleCount


