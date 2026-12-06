-- Prove2me | Definitions.hex_0a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingSmulRightConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingSmulRightConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:03:53.524378+00:00
-- url     : https://prove2.me/theorems/0a69f7de-4070-5cab-9004-b5846a23b2dd
-- title:
--   Weil Pairing Smul Right Conj
-- statement:
--   Definitions and structural lemmas for Weil Pairing Smul Right Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingSmulRightConj.lean

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
noncomputable section
namespace GlobalTheory.CM.ActRight
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CM.ActRight
end


