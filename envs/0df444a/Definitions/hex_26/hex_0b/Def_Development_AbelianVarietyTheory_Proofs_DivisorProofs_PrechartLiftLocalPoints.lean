-- Prove2me | Definitions.hex_26.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartLiftLocalPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartLiftLocalPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:07:06.917299+00:00
-- url     : https://prove2.me/theorems/260b3b99-f3cf-5621-8d76-026813c29a68
-- title:
--   Prechart Lift Local Points
-- statement:
--   Definitions and structural lemmas for Prechart Lift Local Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrechartLiftLocalPoints.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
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


