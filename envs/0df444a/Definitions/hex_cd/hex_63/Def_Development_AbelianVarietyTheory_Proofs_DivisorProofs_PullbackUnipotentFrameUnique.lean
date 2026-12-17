-- Prove2me | Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackUnipotentFrameUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackUnipotentFrameUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:55:21.724816+00:00
-- url     : https://prove2.me/theorems/cd63497a-adc4-58af-9cc1-bb619f4df11d
-- title:
--   Pullback Unipotent Frame Unique
-- statement:
--   Definitions and structural lemmas for Pullback Unipotent Frame Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackUnipotentFrameUnique.lean

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_a5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTriangularFactorUniqueStatement
import Definitions.hex_3c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFramesTriangularChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.FlagFibre (Low)
namespace GlobalTheory.FlagCell
end GlobalTheory.FlagCell


