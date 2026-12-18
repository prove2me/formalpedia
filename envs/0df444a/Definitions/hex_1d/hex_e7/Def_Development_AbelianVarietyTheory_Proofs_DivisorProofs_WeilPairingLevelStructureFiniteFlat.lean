-- Prove2me | Definitions.hex_1d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLevelStructureFiniteFlat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingLevelStructureFiniteFlat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T23:13:46.170835+00:00
-- url     : https://prove2.me/theorems/1de77873-c417-5fbe-a702-eb65238f20ee
-- title:
--   Weil Pairing Level Structure Finite Flat
-- statement:
--   Definitions and structural lemmas for Weil Pairing Level Structure Finite Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingLevelStructureFiniteFlat.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_8a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOfLocalPrime
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
import Definitions.hex_46.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLocalPointsStatement
import Definitions.hex_af.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrouplikeOfMultiplicativeFunctionHopfStatement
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


