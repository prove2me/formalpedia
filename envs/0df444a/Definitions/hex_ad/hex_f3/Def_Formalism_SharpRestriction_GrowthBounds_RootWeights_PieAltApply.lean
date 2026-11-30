-- Prove2me | Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:40:09.06829+00:00
-- url     : https://prove2.me/theorems/adf3492c-6ee5-49dc-8166-7f8d5546dc05
-- title:
--   Pie Alt Apply
-- statement:
--   Definitions and structural lemmas for Pie Alt Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PieAltApply.lean

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
def pie_cnt {n b : ℕ} (s : Sym (Fin n) b) : Fin n → ℕ := fun i => (s : Multiset (Fin n)).count i
end Formalism.MainNotions.G.GLWeightTheory


