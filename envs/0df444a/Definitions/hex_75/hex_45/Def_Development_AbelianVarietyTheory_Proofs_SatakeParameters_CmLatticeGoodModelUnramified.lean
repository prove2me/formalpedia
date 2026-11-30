-- Prove2me | Definitions.hex_75.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmLatticeGoodModelUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmLatticeGoodModelUnramified
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:24.128229+00:00
-- url     : https://prove2.me/theorems/75452e94-8a45-5984-aa44-cea32659eeef
-- title:
--   Cm Lattice Good Model Unramified
-- statement:
--   Definitions and structural lemmas for Cm Lattice Good Model Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmLatticeGoodModelUnramified.lean

import Mathlib
import Definitions.hex_1e.hex_01.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CmAllOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField ReciprocityTheory.ChartRestriction.L1
namespace GlobalTheory.ArtinClassCM
end GlobalTheory.ArtinClassCM


