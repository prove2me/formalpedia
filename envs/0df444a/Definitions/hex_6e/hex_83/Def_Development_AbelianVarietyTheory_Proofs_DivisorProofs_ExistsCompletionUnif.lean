-- Prove2me | Definitions.hex_6e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionUnif
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionUnif
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:24:02.367345+00:00
-- url     : https://prove2.me/theorems/6e83a4ba-2853-57bf-90cb-fe552ce0dfe4
-- title:
--   Exists Completion Unif
-- statement:
--   Definitions and structural lemmas for Exists Completion Unif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompletionUnif.lean

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerActionSemiAbelianAlongTraitsOverModuliStatement
import Definitions.hex_fc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeEquivCompletedLocalRingStatement
import Definitions.hex_99.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeIntStalk
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsActionPullbackUniversalUnitary
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.UPoinc.GPeriods
end GlobalTheory.UPoinc.GPeriods
end


