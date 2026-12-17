-- Prove2me | Definitions.hex_0f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameCompositionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameCompositionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:02:05.712693+00:00
-- url     : https://prove2.me/theorems/0fe65425-2ae7-5227-b85e-432b32f7a4f7
-- title:
--   Eigen Frame Composition Statement
-- statement:
--   Definitions and structural lemmas for Eigen Frame Composition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameCompositionStatement.lean

import Mathlib
import Definitions.hex_8d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameComposition
import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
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


