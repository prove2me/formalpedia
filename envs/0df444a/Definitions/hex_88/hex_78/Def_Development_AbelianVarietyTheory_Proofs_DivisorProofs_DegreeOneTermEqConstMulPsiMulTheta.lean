-- Prove2me | Definitions.hex_88.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneTermEqConstMulPsiMulTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneTermEqConstMulPsiMulTheta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:00:08.174495+00:00
-- url     : https://prove2.me/theorems/887891ba-ebb3-53ba-8fb2-54b10b447697
-- title:
--   Degree One Term Eq Const Mul Psi Mul Theta
-- statement:
--   Definitions and structural lemmas for Degree One Term Eq Const Mul Psi Mul Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeOneTermEqConstMulPsiMulTheta.lean

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiZeroMulRigidificationConstantNeZeroStatement
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneFamilyTermEqPsiThetaValueCharacterStatement
import Definitions.hex_73.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGeneratorOfPsiCoordinateStatement
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseElementThetaTermIntegralPointStatement
import Definitions.hex_a8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfIsUnitConstantClosedPointLocalRingStatement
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
noncomputable section
namespace GlobalTheory.Poinc.IntTerm
end GlobalTheory.Poinc.IntTerm


