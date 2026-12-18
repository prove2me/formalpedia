-- Prove2me | Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedSymmIntBilinFormsEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedSymmIntBilinFormsEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:07:13.770481+00:00
-- url     : https://prove2.me/theorems/57307913-3cb9-5a89-8cb7-5092ef7af650
-- title:
--   Finrank Balanced Symm Int Bilin Forms Eq
-- statement:
--   Definitions and structural lemmas for Finrank Balanced Symm Int Bilin Forms Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankBalancedSymmIntBilinFormsEq.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_bf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulFinrankBalancedSymmIntBilinFormsStatement
import Definitions.hex_6b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsPiStatement
import Definitions.hex_cb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeSubmoduleFiniteIndexNumberFieldStatement
import Definitions.hex_c9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedIntBilinFormsEqOfFiniteIndexStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


