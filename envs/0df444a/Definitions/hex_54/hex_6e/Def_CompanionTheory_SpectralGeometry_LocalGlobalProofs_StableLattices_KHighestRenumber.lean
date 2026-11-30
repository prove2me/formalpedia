-- Prove2me | Definitions.hex_54.hex_6e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_KHighestRenumber
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_KHighestRenumber
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T16:29:29.089285+00:00
-- url     : https://prove2.me/theorems/546ecfe3-7bbf-5cf6-9537-0927f14244ce
-- title:
--   KHighest Renumber
-- statement:
--   Definitions and structural lemmas for KHighest Renumber, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/KHighestRenumber.lean

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Theorems.hex_9f.hex_36.Thm_GlobalTheory_LowestKTypeDetermines_eq_zero_of_nsq
import Theorems.hex_f6.hex_c4.Thm_GlobalTheory_LowestKTypeDetermines_lowK_add
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_LowestKTypeDetermines_nsq_add_cone
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_LowestKTypeDetermines_nsq_comp
import Theorems.hex_6c.hex_22.Thm_GlobalTheory_LowestKTypeDetermines_rhoC_perm
import Theorems.hex_fc.hex_ec.Thm_GlobalTheory_LowestKTypeDetermines_strictAnti_add_rho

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
namespace GlobalTheory.CompanionTheory.LowestData
open Formalism.REAL (KHighest)
open GlobalTheory.LowestKTypeDetermines (rhoC_perm lowK_add strictAnti_add_rho nsq_add_cone eq_zero_of_nsq nsq_comp)
variable {n : ℕ}
end GlobalTheory.CompanionTheory.LowestData


