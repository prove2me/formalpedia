-- Prove2me | Definitions.hex_53.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitiveOfLaws
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitiveOfLaws
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:04:59.801366+00:00
-- url     : https://prove2.me/theorems/5318ebc8-82d5-516e-938a-fe98a8feb10e
-- title:
--   Level Map Fibre Simply Transitive Of Laws
-- statement:
--   Definitions and structural lemmas for Level Map Fibre Simply Transitive Of Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelMapFibreSimplyTransitiveOfLaws.lean

import Mathlib
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_b1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixTorsionOfForallGeometric
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.ObjPull
end GlobalTheory.ObjPull
namespace GlobalTheory
end GlobalTheory
namespace GlobalTheory.LevelFibre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Main
variable {l l₂ : Level H} {Xo : Moduli D l} {Xo₂ : Moduli D l₂}
end Main
end GlobalTheory.LevelFibre


