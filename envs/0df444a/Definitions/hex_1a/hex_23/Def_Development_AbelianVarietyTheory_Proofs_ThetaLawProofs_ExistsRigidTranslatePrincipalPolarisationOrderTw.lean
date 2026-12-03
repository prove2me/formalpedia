-- Prove2me | Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:56:46.610225+00:00
-- url     : https://prove2.me/theorems/1a234307-cbb7-52a0-a269-c12d7f8b0b4e
-- title:
--   Exists Rigid Translate Principal Polarisation Order Tw
-- statement:
--   Definitions and structural lemmas for Exists Rigid Translate Principal Polarisation Order Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsRigidTranslatePrincipalPolarisationOrderTw.lean

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_85.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullbackSectionNonzeroLocus
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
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
noncomputable section
namespace GlobalTheory.RigidTranslate
open GlobalTheory.CoordToExt GlobalTheory.PolTranslate
section Calculus
variable {X Y Z : Scheme.{0}}
abbrev diff (L : LB X) (u v : Y ⟶ X) : LB Y := LB.LinComb L (K := Fin 2) ![u, v] ![1, -1]
end Calculus
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
abbrev rigTransl (L : LB A.left) (t : 𝟙_ (Over S) ⟶ A) : LB A.left := diff L (transl t).left (toUnit A ≫ t).left
variable {L : LB A.left} {t : 𝟙_ (Over S) ⟶ A}
end GlobalTheory.RigidTranslate


