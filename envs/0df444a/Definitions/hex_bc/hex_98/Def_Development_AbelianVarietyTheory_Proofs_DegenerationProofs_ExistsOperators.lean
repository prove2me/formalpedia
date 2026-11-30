-- Prove2me | Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:24:53.38755+00:00
-- url     : https://prove2.me/theorems/bc98459c-2367-5e17-b3e1-ec7254f78e8b
-- title:
--   Exists Operators
-- statement:
--   Definitions and structural lemmas for Exists Operators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsOperators.lean

import Mathlib
import Definitions.hex_9b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ThetaReal
end GlobalTheory.ThetaReal
end


