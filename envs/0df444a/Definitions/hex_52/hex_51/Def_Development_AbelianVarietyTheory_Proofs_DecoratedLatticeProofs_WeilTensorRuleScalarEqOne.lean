-- Prove2me | Definitions.hex_52.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilTensorRuleScalarEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilTensorRuleScalarEqOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T17:11:26.338179+00:00
-- url     : https://prove2.me/theorems/52517518-8925-5e9e-adc2-830b3ab2d96c
-- title:
--   Weil Tensor Rule Scalar Eq One
-- statement:
--   Definitions and structural lemmas for Weil Tensor Rule Scalar Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilTensorRuleScalarEqOne.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_5d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepOrthogonalSumEqUnitSmulProductStatement
import Definitions.hex_f7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionalInvarianceProductStatement
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
namespace GlobalTheory.TensorScalarOne
variable {D : D7}
def ProdLaw (ψ : AddChar (AF D.host.F) ℂ) {S A B T : HSp D} (o : OrthDec S A B) (omS : Om S T) (omA : Om A T)
    (omB : Om B T) (a : GA D A) (b : GA D B) (h : GA D T) (c : ℂ) : Prop :=
  ∀ fA fB, IsThetaFunO ψ A T fA → IsThetaFunO ψ B T fB →
    omS (o.emb (a, b), h) (o.boxS T fA fB) = c • o.boxS T (omA (a, h) fA) (omB (b, h) fB)
variable {ψ : AddChar (AF D.host.F) ℂ} {S A B T : HSp D} (o : OrthDec S A B) (omS : Om S T) (omA : Om A T)
    (omB : Om B T)
end GlobalTheory.TensorScalarOne
namespace GlobalTheory.TensorScalarOne
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S A B T : HSp D} {o : OrthDec S A B} {omS : Om S T} {omA : Om A T}
    {omB : Om B T} {χA χB χT : (AE D)ˣ →* Circle}
end GlobalTheory.TensorScalarOne
namespace GlobalTheory.TensorScalarOne
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S A B T : HSp D} {o : OrthDec S A B} {omS : Om S T} {omA : Om A T}
    {omB : Om B T} {χA χB χT : (AE D)ˣ →* Circle}
end GlobalTheory.TensorScalarOne
namespace GlobalTheory.TensorScalarOne
end GlobalTheory.TensorScalarOne
end


