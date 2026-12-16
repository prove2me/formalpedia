-- Prove2me | Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothRefinementPolyFan
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothRefinementPolyFan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:08:29.246266+00:00
-- url     : https://prove2.me/theorems/4d1a22cc-d32a-5ac2-a52a-15d2840fa753
-- title:
--   Exists Invariant Smooth Refinement Poly Fan
-- statement:
--   Definitions and structural lemmas for Exists Invariant Smooth Refinement Poly Fan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantSmoothRefinementPolyFan.lean

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaxSimplicialCellMultiplicityLtTopOfIsPolyFanStatement
import Definitions.hex_13.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionLowersMaxCellMultiplicityStatement
import Definitions.hex_82.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.PolFan
end GlobalTheory.PolFan


