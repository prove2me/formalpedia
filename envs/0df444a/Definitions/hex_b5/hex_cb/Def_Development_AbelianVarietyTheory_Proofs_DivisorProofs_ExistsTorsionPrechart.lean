-- Prove2me | Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechart
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T22:41:49.918213+00:00
-- url     : https://prove2.me/theorems/b5cb704f-d17b-5d7f-81cf-b21b999e1fc0
-- title:
--   Exists Torsion Prechart
-- statement:
--   Definitions and structural lemmas for Exists Torsion Prechart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionPrechart.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingOfIsAlgClosed
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyClosedAnalyticNonemptyStatement
import Definitions.hex_a5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDoubledDarbouxCoordinatesStatement
import Definitions.hex_68.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOpenLocalizationStatement
import Definitions.hex_95.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDenseOpenAnalyticStatement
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


