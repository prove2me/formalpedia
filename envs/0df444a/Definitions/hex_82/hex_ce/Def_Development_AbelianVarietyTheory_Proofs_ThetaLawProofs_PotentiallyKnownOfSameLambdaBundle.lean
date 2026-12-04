-- Prove2me | Definitions.hex_82.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundle
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:45:25.954149+00:00
-- url     : https://prove2.me/theorems/82ce1f62-a1ef-5b1d-ba87-1721d32dd1a4
-- title:
--   Potentially Known Of Same Lambda Bundle
-- statement:
--   Definitions and structural lemmas for Potentially Known Of Same Lambda Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/PotentiallyKnownOfSameLambdaBundle.lean

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_58.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslateStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
namespace GlobalTheory.KeyFam.SameLam
open GlobalTheory.ZM.SiegPull
section Prod
variable {S S' X Y : Scheme.{0}} {A : Over S} [GrpObj A]
def IsProd (A : Over S) [GrpObj A] (u v w : X ⟶ A.left) : Prop :=
  ∃ (s : X ⟶ S) (x y : Over.mk s ⟶ A), x.left = u ∧ y.left = v ∧ (x * y).left = w
end Prod
end GlobalTheory.KeyFam.SameLam


