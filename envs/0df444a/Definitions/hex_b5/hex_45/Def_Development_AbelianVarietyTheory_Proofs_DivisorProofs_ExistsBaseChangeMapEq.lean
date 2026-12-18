-- Prove2me | Definitions.hex_b5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeMapEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeMapEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:09:24.559343+00:00
-- url     : https://prove2.me/theorems/b545a5b9-73f8-5d85-bfa3-423c1a8fa64e
-- title:
--   Exists Base Change Map Eq
-- statement:
--   Definitions and structural lemmas for Exists Base Change Map Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseChangeMapEq.lean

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
namespace GlobalTheory.PDivDescend
section Bialg
variable {R K A B : Type} [CommRing R] [CommRing K] [Algebra R K] [CommRing A] [Bialgebra R A]
  [CommRing B] [Bialgebra R B]
end Bialg
end GlobalTheory.PDivDescend


