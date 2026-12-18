-- Prove2me | Definitions.hex_27.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedThetaConstantEqScalarRootMulUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedThetaConstantEqScalarRootMulUnitStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:06:18.153379+00:00
-- url     : https://prove2.me/theorems/27a49f93-a29b-5807-98ac-850b02430e33
-- title:
--   Normalised Theta Constant Eq Scalar Root Mul Unit Statement
-- statement:
--   Definitions and structural lemmas for Normalised Theta Constant Eq Scalar Root Mul Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedThetaConstantEqScalarRootMulUnitStatement.lean

import Mathlib
import Definitions.hex_26.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedThetaConstantEqScalarRootMulUnit
import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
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
open GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory


