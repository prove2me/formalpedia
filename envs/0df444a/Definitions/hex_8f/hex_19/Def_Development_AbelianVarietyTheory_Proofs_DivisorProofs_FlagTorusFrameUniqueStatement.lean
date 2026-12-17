-- Prove2me | Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameUniqueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:31:49.622476+00:00
-- url     : https://prove2.me/theorems/8f197bd1-687f-5593-998a-a69c01b65b36
-- title:
--   Flag Torus Frame Unique Statement
-- statement:
--   Definitions and structural lemmas for Flag Torus Frame Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusFrameUniqueStatement.lean

import Mathlib
import Definitions.hex_60.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameUnique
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


