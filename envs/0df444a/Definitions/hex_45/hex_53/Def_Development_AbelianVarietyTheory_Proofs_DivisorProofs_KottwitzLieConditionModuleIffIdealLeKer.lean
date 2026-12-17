-- Prove2me | Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzLieConditionModuleIffIdealLeKer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzLieConditionModuleIffIdealLeKer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:32:28.369004+00:00
-- url     : https://prove2.me/theorems/45533e32-1be1-5ec6-9b82-94cabf7e41a2
-- title:
--   Kottwitz Lie Condition Module Iff Ideal Le Ker
-- statement:
--   Definitions and structural lemmas for Kottwitz Lie Condition Module Iff Ideal Le Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzLieConditionModuleIffIdealLeKer.lean

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_54.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenDecompositionIffShiftedProductsKillComaximaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
noncomputable section
namespace GlobalTheory.UPel.HT.LieLin
open Matrix
end GlobalTheory.UPel.HT.LieLin


