-- Prove2me | Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:10.018025+00:00
-- url     : https://prove2.me/theorems/73bc70ef-96d6-5fca-9692-f743f13cd54d
-- title:
--   Theta Product Orthogonal Sum
-- statement:
--   Definitions and structural lemmas for Theta Product Orthogonal Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open Matrix
namespace GlobalTheory.DualOrthSum
open GlobalTheory.HermFrame
end GlobalTheory.DualOrthSum


