-- Prove2me | Definitions.hex_01.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralSectionsExtendOverFiniteModificatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralSectionsExtendOverFiniteModificatStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:59:09.968576+00:00
-- url     : https://prove2.me/theorems/019fb4c1-8e6b-5f18-9921-6e13c08d1fa0
-- title:
--   Locally Integral Sections Extend Over Finite Modificat Statement
-- statement:
--   Definitions and structural lemmas for Locally Integral Sections Extend Over Finite Modificat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyIntegralSectionsExtendOverFiniteModificatStatement.lean

import Mathlib
import Definitions.hex_55.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralSectionsExtendOverFiniteModificat
import Definitions.hex_5f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


