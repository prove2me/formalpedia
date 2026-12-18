-- Prove2me | Definitions.hex_c4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualCoalgebraIsoLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualCoalgebraIsoLevel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:49:18.778129+00:00
-- url     : https://prove2.me/theorems/c4971022-2157-59d9-aebc-7906c4bf5def
-- title:
--   Cartier Dual Coalgebra Iso Level
-- statement:
--   Definitions and structural lemmas for Cartier Dual Coalgebra Iso Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualCoalgebraIsoLevel.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_58.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLevelStructureFiniteFlatStatement
import Definitions.hex_08.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualityTensorPairingCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GroupBplus.Aff
end GlobalTheory.GroupBplus.Aff


