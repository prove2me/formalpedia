-- Prove2me | Definitions.hex_9d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominant
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:30:20.260253+00:00
-- url     : https://prove2.me/theorems/9d0256a3-7964-5668-8b87-de20374d2db4
-- title:
--   Exists Function Field Of Is Dominant
-- statement:
--   Definitions and structural lemmas for Exists Function Field Of Is Dominant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFunctionFieldOfIsDominant.lean

import Mathlib
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
namespace GlobalTheory.ZH
open GlobalTheory.Points
end GlobalTheory.ZH


