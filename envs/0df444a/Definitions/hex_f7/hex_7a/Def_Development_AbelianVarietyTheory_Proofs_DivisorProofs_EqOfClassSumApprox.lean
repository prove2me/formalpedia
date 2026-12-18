-- Prove2me | Definitions.hex_f7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfClassSumApprox
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfClassSumApprox
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:39:54.393541+00:00
-- url     : https://prove2.me/theorems/f77aecdd-eff3-5627-acc7-49fd3de57b82
-- title:
--   Eq Of Class Sum Approx
-- statement:
--   Definitions and structural lemmas for Eq Of Class Sum Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfClassSumApprox.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_9b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeEqOfNatCastEqZero
import Definitions.hex_c9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureStalkFibre
import Definitions.hex_56.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenNonemptyCrystallineTrait
import Definitions.hex_54.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEquivLabelledLatticesUnitaryTraits
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsUnitaryClassicalTraitStatement
import Definitions.hex_eb.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsExtendToDeeperLevelStatement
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
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UPoinc.GalLab
end GlobalTheory.UPoinc.GalLab


