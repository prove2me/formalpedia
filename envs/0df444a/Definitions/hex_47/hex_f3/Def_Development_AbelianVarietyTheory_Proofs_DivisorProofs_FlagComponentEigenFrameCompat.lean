-- Prove2me | Definitions.hex_47.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentEigenFrameCompat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentEigenFrameCompat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:18:07.79696+00:00
-- url     : https://prove2.me/theorems/47f3dd43-baa1-5dd5-b22c-5d071b3d95bd
-- title:
--   Flag Component Eigen Frame Compat
-- statement:
--   Definitions and structural lemmas for Flag Component Eigen Frame Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentEigenFrameCompat.lean

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_aa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCellOfLeadingMinorsStatement
import Definitions.hex_2f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermutationLeadingMinorsStatement
import Definitions.hex_27.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentEigenframeOnAffineOpenStatement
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
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Cell
end GlobalTheory.ShFam.Cell


