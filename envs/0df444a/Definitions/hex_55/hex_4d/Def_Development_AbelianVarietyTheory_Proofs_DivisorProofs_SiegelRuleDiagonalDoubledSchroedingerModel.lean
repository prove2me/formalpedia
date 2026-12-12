-- Prove2me | Definitions.hex_55.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelRuleDiagonalDoubledSchroedingerModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelRuleDiagonalDoubledSchroedingerModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:04:26.954955+00:00
-- url     : https://prove2.me/theorems/554de9ab-25f2-5d4a-ad73-aff222a82f07
-- title:
--   Siegel Rule Diagonal Doubled Schroedinger Model
-- statement:
--   Definitions and structural lemmas for Siegel Rule Diagonal Doubled Schroedinger Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelRuleDiagonalDoubledSchroedingerModel.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ad.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHeisenbergInvariantFormEqSmulDiagonalIntStatement
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalThetaIntegralEqNonzeroMulDiagonalStatement
import Definitions.hex_c1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalThetaIntegralSiegelRuleDoubledWeilStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DiagSiegel
open MeasureTheory
end GlobalTheory.DiagSiegel
end


