-- Prove2me | Definitions.hex_15.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMLevPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafMLevPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:26.73341+00:00
-- url     : https://prove2.me/theorems/15b606c4-a962-5d87-a8dc-7c05822c7e55
-- title:
--   Leaf MLev Pf
-- statement:
--   Definitions and structural lemmas for Leaf MLev Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMLevPf.lean

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.TubeCut
abbrev levF (n : SimplexCategoryᵒᵖ) : Spc ⥤ Spc := (evaluation SimplexCategoryᵒᵖ PSh).obj n ⋙ disc
end LateralTheory.CohomologicalPurity.TubeCut


