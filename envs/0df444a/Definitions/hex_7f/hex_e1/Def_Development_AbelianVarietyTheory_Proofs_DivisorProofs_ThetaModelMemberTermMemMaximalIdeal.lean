-- Prove2me | Definitions.hex_7f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelMemberTermMemMaximalIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModelMemberTermMemMaximalIdeal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:38:52.996845+00:00
-- url     : https://prove2.me/theorems/7fe18800-1f7d-5728-9e84-200fe530ce84
-- title:
--   Theta Model Member Term Mem Maximal Ideal
-- statement:
--   Definitions and structural lemmas for Theta Model Member Term Mem Maximal Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaModelMemberTermMemMaximalIdeal.lean

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_c1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemberTermsIntegralUnitShift
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberTermsIsThetaTermsTorsionFrames
import Definitions.hex_b8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalTorsionPointLiftSectionTorusExtension
import Definitions.hex_1a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantPointDescendsToSection
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
namespace GlobalTheory.Poinc.Sep.HighTerms
end GlobalTheory.Poinc.Sep.HighTerms


