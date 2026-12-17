-- Prove2me | Definitions.hex_29.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSmoothStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSmoothStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:16:14.426532+00:00
-- url     : https://prove2.me/theorems/2968f305-bbf0-5258-8e6c-145199bee73b
-- title:
--   Flag Torus Frame Smooth Statement
-- statement:
--   Definitions and structural lemmas for Flag Torus Frame Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusFrameSmoothStatement.lean

import Mathlib
import Definitions.hex_c9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSmooth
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


