-- Prove2me | Definitions.hex_0e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDualRepresentableAffineBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDualRepresentableAffineBaseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:04:28.072137+00:00
-- url     : https://prove2.me/theorems/0ed3f3d1-892e-5fe0-94dc-dcf06b9ec188
-- title:
--   Abelian Scheme Dual Representable Affine Base Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Dual Representable Affine Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDualRepresentableAffineBaseStatement.lean

import Mathlib
import Definitions.hex_81.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDualRepresentableAffineBase
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


