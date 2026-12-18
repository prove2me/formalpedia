-- Prove2me | Definitions.hex_be.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFamily
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T05:22:51.623671+00:00
-- url     : https://prove2.me/theorems/be653221-7b53-50c4-ad98-168754bcd078
-- title:
--   Exists Mumford Family
-- statement:
--   Definitions and structural lemmas for Exists Mumford Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordFamily.lean

import Mathlib
import Definitions.hex_5a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XMemNonZeroDivisors
import Definitions.hex_51.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsRelParam
import Definitions.hex_25.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbLocusIffOfMonomialTau
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NTorsionRationalCanonicalFamilyDividedDataStatement
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalMumfordFamilyMonomialPeriodsStatement
import Definitions.hex_28.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullData
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFactorUniformisedGroupsBaseChange
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart GlobalTheory.Mum
namespace GlobalTheory.TChart
end GlobalTheory.TChart


