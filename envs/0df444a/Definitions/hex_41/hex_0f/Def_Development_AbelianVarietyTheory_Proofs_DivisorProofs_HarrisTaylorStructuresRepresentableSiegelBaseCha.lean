-- Prove2me | Definitions.hex_41.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorStructuresRepresentableSiegelBaseCha
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorStructuresRepresentableSiegelBaseCha
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:51:00.661962+00:00
-- url     : https://prove2.me/theorems/410ff64c-18bf-5947-bcb5-7717898de329
-- title:
--   Harris Taylor Structures Representable Siegel Base Cha
-- statement:
--   Definitions and structural lemmas for Harris Taylor Structures Representable Siegel Base Cha, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorStructuresRepresentableSiegelBaseCha.lean

import Mathlib
import Definitions.hex_94.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushSecOfLeft
import Definitions.hex_64.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorStructuresRelativelyRepresentableStatement
import Definitions.hex_19.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectRigidityIdentificationsEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
noncomputable section
namespace GlobalTheory.UPel.HT
open GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp
end GlobalTheory.UPel.HT


