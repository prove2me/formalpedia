-- Prove2me | Definitions.hex_1c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenframeOnAffineOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenframeOnAffineOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:37.219577+00:00
-- url     : https://prove2.me/theorems/1cc20e53-ffd1-5475-8831-4289d4836704
-- title:
--   Flag Toroidal Eigenframe On Affine Open Statement
-- statement:
--   Definitions and structural lemmas for Flag Toroidal Eigenframe On Affine Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagToroidalEigenframeOnAffineOpenStatement.lean

import Mathlib
import Definitions.hex_cb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenframeOnAffineOpen
import Mathlib
import Definitions.hex_8b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameIn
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


