-- Prove2me | Definitions.hex_d7.hex_b6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NumKG
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NumKG
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:36.955742+00:00
-- url     : https://prove2.me/theorems/d7b6c8dd-a0de-5e29-a8aa-d05bc36786ec
-- title:
--   Num KG
-- statement:
--   Definitions and structural lemmas for Num KG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NumKG.lean

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_c7.hex_25.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KTypeCount
import Theorems.hex_6f.hex_24.Thm_GlobalTheory_CompanionTheory_DSNormLt_abs_sig
import Theorems.hex_c7.hex_e2.Thm_GlobalTheory_CompanionTheory_DSNormLt_pair_eq
import Theorems.hex_b4.hex_b3.Thm_GlobalTheory_CompanionTheory_DSNormLt_sig_anti
import Theorems.hex_c2.hex_b9.Thm_GlobalTheory_CompanionTheory_DSNormLt_sig_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace GlobalTheory.CompanionTheory.ClusterNum
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK
open GlobalTheory.CompanionTheory.DSNormLt (sig sig_anti sig_mul pair_eq abs_sig)
open PI.UpqRep
end GlobalTheory.CompanionTheory.ClusterNum


