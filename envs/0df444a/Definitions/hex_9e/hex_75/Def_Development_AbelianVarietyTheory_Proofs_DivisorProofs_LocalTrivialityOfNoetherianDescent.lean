-- Prove2me | Definitions.hex_9e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTrivialityOfNoetherianDescent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTrivialityOfNoetherianDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:35:00.744646+00:00
-- url     : https://prove2.me/theorems/9e75570f-d42c-5eea-9cf2-50eb905f9155
-- title:
--   Local Triviality Of Noetherian Descent
-- statement:
--   Definitions and structural lemmas for Local Triviality Of Noetherian Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalTrivialityOfNoetherianDescent.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFgModel
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundleIsoDescendsToSubringOfFinset
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LocTrivDescent
open GlobalTheory.CechPic
end GlobalTheory.LocTrivDescent
namespace GlobalTheory.LocTrivDescent
open GlobalTheory.CechPic
end GlobalTheory.LocTrivDescent


