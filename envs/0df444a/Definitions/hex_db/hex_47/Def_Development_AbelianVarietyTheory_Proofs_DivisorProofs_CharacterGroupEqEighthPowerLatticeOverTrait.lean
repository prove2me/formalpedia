-- Prove2me | Definitions.hex_db.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupEqEighthPowerLatticeOverTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupEqEighthPowerLatticeOverTrait
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:55:52.354245+00:00
-- url     : https://prove2.me/theorems/db47e2c3-8121-5d04-9c55-ff7df1efb8ff
-- title:
--   Character Group Eq Eighth Power Lattice Over Trait
-- statement:
--   Definitions and structural lemmas for Character Group Eq Eighth Power Lattice Over Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterGroupEqEighthPowerLatticeOverTrait.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Definitions.hex_b2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelOpenAbelianEighthPowerWithBundleStatement
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEighthPowerTraitLatticeEquivLocalExtStatement
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.Poinc.Eq8.PeriodsEighth
end GlobalTheory.Poinc.Eq8.PeriodsEighth


