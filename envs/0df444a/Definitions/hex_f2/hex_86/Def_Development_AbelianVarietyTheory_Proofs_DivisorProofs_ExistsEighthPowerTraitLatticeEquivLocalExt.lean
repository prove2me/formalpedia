-- Prove2me | Definitions.hex_f2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEighthPowerTraitLatticeEquivLocalExt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEighthPowerTraitLatticeEquivLocalExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:20:33.18717+00:00
-- url     : https://prove2.me/theorems/f286a4a9-47b8-5f7e-be87-d2bc96c67707
-- title:
--   Exists Eighth Power Trait Lattice Equiv Local Ext
-- statement:
--   Definitions and structural lemmas for Exists Eighth Power Trait Lattice Equiv Local Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEighthPowerTraitLatticeEquivLocalExt.lean

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_ac.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerUniformisedMonomialPeriodsLatticeIsoStatement
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullUnif
import Definitions.hex_78.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaPos
import Definitions.hex_88.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftCompSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.Poinc.TraitPow
end GlobalTheory.Poinc.TraitPow


