-- Prove2me | Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointsFiniteUnitaryModuliCoefficientField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointsFiniteUnitaryModuliCoefficientField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:11:41.805825+00:00
-- url     : https://prove2.me/theorems/e42b9e6e-962b-509a-9547-93b333cdebb3
-- title:
--   Generic Points Finite Unitary Moduli Coefficient Field
-- statement:
--   Definitions and structural lemmas for Generic Points Finite Unitary Moduli Coefficient Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointsFiniteUnitaryModuliCoefficientField.lean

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
namespace GlobalTheory.XScov
end GlobalTheory.XScov


