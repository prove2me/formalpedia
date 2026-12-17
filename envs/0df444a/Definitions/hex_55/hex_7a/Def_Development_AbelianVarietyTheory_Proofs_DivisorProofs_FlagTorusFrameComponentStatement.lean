-- Prove2me | Definitions.hex_55.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameComponentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameComponentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:42:27.212694+00:00
-- url     : https://prove2.me/theorems/557a39e1-238a-50fd-91e5-3144f279cad9
-- title:
--   Flag Torus Frame Component Statement
-- statement:
--   Definitions and structural lemmas for Flag Torus Frame Component Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusFrameComponentStatement.lean

import Mathlib
import Definitions.hex_0e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameComponent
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


