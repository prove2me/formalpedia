-- Prove2me | Definitions.hex_f7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenspacesOfSeparableMinpoly
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenspacesOfSeparableMinpoly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:29.380606+00:00
-- url     : https://prove2.me/theorems/f7fcda02-640a-51cd-8d76-3ef1796fb17d
-- title:
--   Finrank Eigenspaces Of Separable Minpoly
-- statement:
--   Definitions and structural lemmas for Finrank Eigenspaces Of Separable Minpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenspacesOfSeparableMinpoly.lean

import Mathlib
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial NumberField IsDedekindDomain AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.HT
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
namespace GlobalTheory.EigSum
end GlobalTheory.EigSum


