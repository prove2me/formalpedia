-- Prove2me | Definitions.hex_1e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusEigenFrameCompat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusEigenFrameCompat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:26.576405+00:00
-- url     : https://prove2.me/theorems/1e82b737-b145-5abd-8b2a-59cabc10194f
-- title:
--   Flag Torus Eigen Frame Compat
-- statement:
--   Definitions and structural lemmas for Flag Torus Eigen Frame Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusEigenFrameCompat.lean

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_8c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameWeylPermutationStatement
import Definitions.hex_0f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameCompositionStatement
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


