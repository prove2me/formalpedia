-- Prove2me | Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:40:19.662804+00:00
-- url     : https://prove2.me/theorems/686e76f4-447a-49fe-91fa-92c88aae9716
-- title:
--   Kernel Lemma
-- statement:
--   Definitions and structural lemmas for Kernel Lemma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/KernelLemma.lean

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
def oppCount (ε : Fin n → Bool) (a : Fin n) : ℕ := (univ.filter fun b => ε b ≠ ε a).card
end ReciprocityTheory.ChartRestriction.DS


