-- Prove2me | Definitions.hex_cb.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelOpenAbelianEighthPowerWithBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelOpenAbelianEighthPowerWithBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:45:36.401819+00:00
-- url     : https://prove2.me/theorems/cb9c42b1-6637-534e-a639-55a732b11b5d
-- title:
--   Theta Model Open Abelian Eighth Power With Bundle
-- statement:
--   Definitions and structural lemmas for Theta Model Open Abelian Eighth Power With Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaModelOpenAbelianEighthPowerWithBundle.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_7f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeronNeutralComponentFiniteLevel
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
import Definitions.hex_a0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianFieldPointEqEighthPowerUniversalPullbStatement
import Definitions.hex_12.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperEighthFibrePowerOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.Poinc.Eq8.SharpOnV
end GlobalTheory.Poinc.Eq8.SharpOnV
end


