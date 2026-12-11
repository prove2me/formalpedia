-- Prove2me | Definitions.hex_12.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFormsTensorSectionGenericFibreTransitionGerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFormsTensorSectionGenericFibreTransitionGerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:36:16.29867+00:00
-- url     : https://prove2.me/theorems/12c0d4cc-82e4-5a11-a60a-deb2cd6b6de3
-- title:
--   Local Forms Tensor Section Generic Fibre Transition Ger Statement
-- statement:
--   Definitions and structural lemmas for Local Forms Tensor Section Generic Fibre Transition Ger Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFormsTensorSectionGenericFibreTransitionGerStatement.lean

import Mathlib
import Definitions.hex_19.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFormsTensorSectionGenericFibreTransitionGer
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


