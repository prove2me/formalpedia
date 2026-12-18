-- Prove2me | Definitions.hex_25.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericCoordsDescendSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericCoordsDescendSubfield
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T03:41:51.53862+00:00
-- url     : https://prove2.me/theorems/25490014-014f-5e2d-958e-3e3f82371b5b
-- title:
--   Generic Coords Descend Subfield
-- statement:
--   Definitions and structural lemmas for Generic Coords Descend Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericCoordsDescendSubfield.lean

import Mathlib
import Definitions.hex_98.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleRootsAndEvaluation
import Definitions.hex_f0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleRootsEvaluationInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
namespace GlobalTheory
end GlobalTheory


