-- Prove2me | Definitions.hex_39.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentEigenframeOnAffineOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentEigenframeOnAffineOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:13.696111+00:00
-- url     : https://prove2.me/theorems/3968cbce-578f-5d99-9e69-7c13c8469b85
-- title:
--   Flag Component Eigenframe On Affine Open
-- statement:
--   Definitions and structural lemmas for Flag Component Eigenframe On Affine Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentEigenframeOnAffineOpen.lean

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Cell
end GlobalTheory.ShFam.Cell


