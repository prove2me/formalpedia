-- Prove2me | Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeInclusionEquivariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeInclusionEquivariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:06:32.247201+00:00
-- url     : https://prove2.me/theorems/3753cc42-7d84-5d9b-95c2-4fee1e3757b9
-- title:
--   Hodge Inclusion Equivariant Statement
-- statement:
--   Definitions and structural lemmas for Hodge Inclusion Equivariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeInclusionEquivariantStatement.lean

import Mathlib
import Definitions.hex_3d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeInclusionEquivariant
import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.AbDatum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


