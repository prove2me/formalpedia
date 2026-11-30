-- Prove2me | Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpSchemeMonHomSquareLiftOneRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpSchemeMonHomSquareLiftOneRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T22:37:59.857764+00:00
-- url     : https://prove2.me/theorems/96ca5105-b38d-5a41-9b10-ba8646699569
-- title:
--   Grp Scheme Mon Hom Square Lift One Right
-- statement:
--   Definitions and structural lemmas for Grp Scheme Mon Hom Square Lift One Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpSchemeMonHomSquareLiftOneRight.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_cc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentLinearisedLineBundleGaloisCover
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundle
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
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
noncomputable section
namespace GlobalTheory.UPel.HT.Hecke.PullInj
variable {X Y Z : Scheme.{0}}
end GlobalTheory.UPel.HT.Hecke.PullInj
namespace GlobalTheory.UPel.HT.Hecke.PullInj
variable {S : Scheme.{0}}
end GlobalTheory.UPel.HT.Hecke.PullInj


