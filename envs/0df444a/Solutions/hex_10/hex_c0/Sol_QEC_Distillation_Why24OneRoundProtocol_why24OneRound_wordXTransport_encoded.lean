-- Prove2me | solution 1 for QEC.Distillation.Why24OneRoundProtocol.why24OneRound_wordXTransport_encoded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:51:11.791172+00:00
-- url     : https://prove2.me/submissions/59327a85-85b4-4d89-84f1-82cfaa7827d1

import Definitions.hex_13.hex_85.Def_QEC_Coding_QuditQubitConversion_ResourceCircuit
import Definitions.hex_e3.hex_39.Def_QEC_Distillation_Core_FiniteDecodedTrace
import Definitions.hex_3d.hex_01.Def_QEC_Distillation_Core_FiniteInstrumentBinaryRun
import Definitions.hex_c3.hex_aa.Def_QEC_Distillation_PrimeQuditProtocol_MagicResource
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_1b.hex_7b.Def_QEC_Distillation_Core_Overhead
import Definitions.hex_c1.hex_ea.Def_QEC_Distillation_ConstantOverheadProtocol_AlgebraicGeometryFamily
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_39.hex_64.Def_QEC_Semantics_Instruments_Sequential_Composition
import Definitions.hex_8a.hex_97.Def_QEC_Semantics_Instruments_Registers_ProductDensity
import Definitions.hex_58.hex_60.Def_QEC_Semantics_Instruments_Registers_Marginal
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_19.hex_3b.Def_QEC_Semantics_Channels_Instrument
import Definitions.hex_e8.hex_e6.Def_QEC_Distillation_ConstantOverheadProtocol_OneRound
import Theorems.hex_46.hex_53.Thm_QEC_Distillation_Why24OneRoundProtocol_why24OneRound_wordXTransport_cosetKet
import Theorems.hex_4f.hex_83.Thm_QEC_Distillation_KT19PrimeQuditCSS_CubicRowFamily_encodedCode_encode_eq_encodingLinearMap


set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Why24OneRoundProtocol
open QEC.Coding
open QEC.Coding.AlgebraicGeometry
open QEC.Coding.AlgebraicGeometry.GarciaStichtenothParameters
open QEC.Distillation
open QEC.Distillation.Why24AGFamily
open QEC.Distillation.KT19PrimeQuditCSS
open QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS
open QEC.Distillation.Why24WeightedTriorthogonalCSS
open QEC.Distillation.Why24WeightedTriorthogonalCSS.WeightedTriorthogonalMatrix
open QEC.Semantics
open scoped BigOperators ComplexOrder
attribute [local instance]
  QEC.Distillation.KT19PrimeQuditCSS.primeQuditRegisterLabelFintype
attribute [local instance] QEC.Distillation.Why24OneRoundProtocol.instWhy24OneRoundClassicalDecidable
attribute [local instance] QEC.Distillation.KT19PrimeQuditCSS.primeQuditRegisterLabelFintype QEC.Distillation.Why24OneRoundProtocol.instWhy24OneRoundClassicalDecidable
open QEC.Distillation.OneQubitMagic
attribute [local instance 2000] QEC.Distillation.Why24OneRoundProtocol.why24DecoderDirectConstantAlgebra
attribute [local instance 2000] QEC.Distillation.Why24OneRoundProtocol.why24DecoderDirectConstantScalarTower
attribute [local instance 2000] QEC.Distillation.Why24OneRoundProtocol.why24DecoderDirectConstantAlgebra QEC.Distillation.Why24OneRoundProtocol.why24DecoderDirectConstantScalarTower
namespace QEC.Distillation.Why24OneRoundProtocol
theorem _root_.solution
    {Logical Stabilizer Site : Type} [Fintype Logical] [DecidableEq Logical]
    [Fintype Stabilizer] [DecidableEq Stabilizer]
    [Fintype Site] [DecidableEq Site]
    (R : WeightedTriorthogonalMatrix Logical Stabilizer Site)
    (shift : R.StabilizerCarrier)
    (psi : ComputationalBasisRegister F1024 Logical) :
    wordXTransport shift.1 (R.encodedCode.encode psi) =
      R.encodedCode.encode psi := by
  rw [R.encodedCode_encode_eq_encodingLinearMap]
  unfold WeightedTriorthogonalMatrix.encodingLinearMap
  change wordXTransport shift.1
      (∑ logical : Logical → F1024, psi logical • R.cosetKet logical) =
    ∑ logical : Logical → F1024, psi logical • R.cosetKet logical
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro logical _
  rw [map_smul, why24OneRound_wordXTransport_cosetKet]
end QEC.Distillation.Why24OneRoundProtocol
