-- Prove2me | Definitions.hex_ca.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KilledByIdealFiniteEtale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KilledByIdealFiniteEtale
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:39:36.474131+00:00
-- url     : https://prove2.me/theorems/ca801d1e-5afb-50c7-93ac-2339b3ccdedb
-- title:
--   Killed By Ideal Finite Etale
-- statement:
--   Definitions and structural lemmas for Killed By Ideal Finite Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KilledByIdealFiniteEtale.lean

import Mathlib
import Definitions.hex_34.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupSchemes
import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


