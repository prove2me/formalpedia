-- Prove2me | Definitions.hex_47.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryActionBaseChangeSubalgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryActionBaseChangeSubalgebra
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:30:56.856498+00:00
-- url     : https://prove2.me/theorems/47e97629-9d77-5462-a3cf-215eed53b006
-- title:
--   Unitary Action Base Change Subalgebra
-- statement:
--   Definitions and structural lemmas for Unitary Action Base Change Subalgebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryActionBaseChangeSubalgebra.lean

import Mathlib
import Definitions.hex_c8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.ZH GlobalTheory.UPoinc GlobalTheory.UCovSep
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UCovSep
end GlobalTheory.UCovSep


