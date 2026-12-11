-- Prove2me | Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarisationOnAbLocusRestrictAffineOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarisationOnAbLocusRestrictAffineOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:33:53.956476+00:00
-- url     : https://prove2.me/theorems/6bfb3b85-0068-5423-8555-f175bfac9536
-- title:
--   Principal Polarisation On Ab Locus Restrict Affine Open Statement
-- statement:
--   Definitions and structural lemmas for Principal Polarisation On Ab Locus Restrict Affine Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalPolarisationOnAbLocusRestrictAffineOpenStatement.lean

import Mathlib
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarisationOnAbLocusRestrictAffineOpen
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


