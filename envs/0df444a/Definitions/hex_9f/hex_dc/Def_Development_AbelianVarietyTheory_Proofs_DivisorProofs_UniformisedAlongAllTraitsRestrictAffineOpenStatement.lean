-- Prove2me | Definitions.hex_9f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedAlongAllTraitsRestrictAffineOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedAlongAllTraitsRestrictAffineOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:18:33.364062+00:00
-- url     : https://prove2.me/theorems/9fdc9234-2bd6-5e12-9cce-a25dfe906b59
-- title:
--   Uniformised Along All Traits Restrict Affine Open Statement
-- statement:
--   Definitions and structural lemmas for Uniformised Along All Traits Restrict Affine Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedAlongAllTraitsRestrictAffineOpenStatement.lean

import Mathlib
import Definitions.hex_3f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedAlongAllTraitsRestrictAffineOpen
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_2c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapGermFromSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


