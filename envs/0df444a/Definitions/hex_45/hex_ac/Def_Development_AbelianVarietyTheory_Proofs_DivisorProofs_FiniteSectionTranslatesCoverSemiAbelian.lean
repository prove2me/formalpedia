-- Prove2me | Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSectionTranslatesCoverSemiAbelian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSectionTranslatesCoverSemiAbelian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:54:24.13465+00:00
-- url     : https://prove2.me/theorems/45ac756e-31b9-5a09-b3e5-f0bfb9df2ad3
-- title:
--   Finite Section Translates Cover Semi Abelian
-- statement:
--   Definitions and structural lemmas for Finite Section Translates Cover Semi Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSectionTranslatesCoverSemiAbelian.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_29.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceOfSmoothFieldOfConnectedSpace
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
import Definitions.hex_5c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionNearClosedFibreDescendsToBaseStatement
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslateMemNearClosedFibreStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


