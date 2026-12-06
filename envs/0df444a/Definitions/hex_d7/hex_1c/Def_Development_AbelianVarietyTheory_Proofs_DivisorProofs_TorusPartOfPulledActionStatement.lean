-- Prove2me | Definitions.hex_d7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPartOfPulledActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPartOfPulledActionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:53:51.866479+00:00
-- url     : https://prove2.me/theorems/d71c3146-97f8-50ea-ad51-8c64b9d2a649
-- title:
--   Torus Part Of Pulled Action Statement
-- statement:
--   Definitions and structural lemmas for Torus Part Of Pulled Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusPartOfPulledActionStatement.lean

import Mathlib
import Definitions.hex_61.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPartOfPulledAction
import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart


