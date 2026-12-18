-- Prove2me | Definitions.hex_7f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelPDivisibleExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelPDivisibleExtension
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:24:13.624694+00:00
-- url     : https://prove2.me/theorems/7f9329fa-55fd-544c-814a-9b6a8bed9562
-- title:
--   Pel PDivisible Extension
-- statement:
--   Definitions and structural lemmas for Pel PDivisible Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelPDivisibleExtension.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_ce.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualCoalgebraIsoLevelStatement
import Definitions.hex_b5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeMapEq
import Definitions.hex_bd.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubWeilEqTransport
import Definitions.hex_0f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitCubWeilTorsMap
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
end


