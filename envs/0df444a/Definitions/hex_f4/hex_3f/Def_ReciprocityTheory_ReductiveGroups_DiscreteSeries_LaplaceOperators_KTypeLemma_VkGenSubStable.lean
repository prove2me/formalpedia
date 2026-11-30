-- Prove2me | Definitions.hex_f4.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VkGenSubStable
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VkGenSubStable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:50:52.902419+00:00
-- url     : https://prove2.me/theorems/f43f536a-771b-4260-b782-76f6312fc3e6
-- title:
--   Vk Gen Sub Stable
-- statement:
--   Definitions and structural lemmas for Vk Gen Sub Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VkGenSubStable.lean

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
section VK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
end VK
section GenKill
variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
end GenKill
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


