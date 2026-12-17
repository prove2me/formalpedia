-- Prove2me | Definitions.hex_8d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameComposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameComposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:44:44.584006+00:00
-- url     : https://prove2.me/theorems/8d63bf4c-44d4-57c1-88b0-ae7929132a05
-- title:
--   Eigen Frame Composition
-- statement:
--   Definitions and structural lemmas for Eigen Frame Composition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameComposition.lean

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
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
namespace GlobalTheory.FrameTri
end GlobalTheory.FrameTri


