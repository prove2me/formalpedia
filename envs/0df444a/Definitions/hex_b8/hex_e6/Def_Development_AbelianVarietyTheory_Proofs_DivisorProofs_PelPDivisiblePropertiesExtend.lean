-- Prove2me | Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelPDivisiblePropertiesExtend
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PelPDivisiblePropertiesExtend
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:11.698698+00:00
-- url     : https://prove2.me/theorems/b8e63e31-0f97-58aa-a4d3-640cbc58e049
-- title:
--   Pel PDivisible Properties Extend
-- statement:
--   Definitions and structural lemmas for Pel PDivisible Properties Extend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PelPDivisiblePropertiesExtend.lean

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
namespace GlobalTheory.GroupBplus.Aff.Descent
variable {p : ℕ} {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
end GlobalTheory.GroupBplus.Aff.Descent
namespace GlobalTheory.GroupBplus.Aff.Descent
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
end GlobalTheory.GroupBplus.Aff.Descent
namespace GlobalTheory.GroupBplus.Aff.Descent
end GlobalTheory.GroupBplus.Aff.Descent


