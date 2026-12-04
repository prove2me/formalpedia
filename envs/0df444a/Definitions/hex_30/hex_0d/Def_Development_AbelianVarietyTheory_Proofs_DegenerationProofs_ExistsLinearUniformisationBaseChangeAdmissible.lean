-- Prove2me | Definitions.hex_30.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLinearUniformisationBaseChangeAdmissible
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLinearUniformisationBaseChangeAdmissible
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:12:57.998624+00:00
-- url     : https://prove2.me/theorems/300dcff4-7593-5cd3-a1ee-0ad3da5b6414
-- title:
--   Exists Linear Uniformisation Base Change Admissible
-- statement:
--   Definitions and structural lemmas for Exists Linear Uniformisation Base Change Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLinearUniformisationBaseChangeAdmissible.lean

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
namespace GlobalTheory.Ex.Trait
end GlobalTheory.Ex.Trait


