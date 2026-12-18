-- Prove2me | Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLocalPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLocalPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:35:56.067211+00:00
-- url     : https://prove2.me/theorems/1ffaac95-f7d2-5bb8-8805-ed6b7a666abc
-- title:
--   Level Structure Local Points
-- statement:
--   Definitions and structural lemmas for Level Structure Local Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureLocalPoints.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_52.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointSection
import Definitions.hex_49.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsGroup
import Definitions.hex_82.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparateStatement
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
attribute [local instance] GlobalTheory.HopfShear.pointsGroup
end GlobalTheory.GroupBplus.Aff


