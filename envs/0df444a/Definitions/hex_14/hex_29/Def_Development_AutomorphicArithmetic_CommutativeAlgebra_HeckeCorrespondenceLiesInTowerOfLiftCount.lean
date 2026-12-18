-- Prove2me | Definitions.hex_14.hex_29.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HeckeCorrespondenceLiesInTowerOfLiftCount
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_HeckeCorrespondenceLiesInTowerOfLiftCount
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:38:25.052489+00:00
-- url     : https://prove2.me/theorems/142950e1-cf7f-5363-9987-0fc7740a28ae
-- title:
--   Hecke Correspondence Lies In Tower Of Lift Count
-- statement:
--   Definitions and structural lemmas for Hecke Correspondence Lies In Tower Of Lift Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HeckeCorrespondenceLiesInTowerOfLiftCount.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InvMemLatMonoidOfMemAwaySupp
import Definitions.hex_cc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfEtaleSurjectiveStatement
import Definitions.hex_a1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProjStatement
import Definitions.hex_17.hex_4d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveSigmaSpecPointsCoproduct
import Definitions.hex_e3.hex_8d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CardFiberEqRelIndexOfNormalQuotient
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_KeyRoot_Descent_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open GlobalTheory.GalV (HTower Splits)
open UpperTheory.Gal.crystallineComparison.Mod (Std TjD TjE KSOKE)
open UpperTheory.Gal.Int.Geo
open scoped TensorProduct
attribute [local instance] Ideal.Quotient.field


