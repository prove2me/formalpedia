-- Prove2me | solution 1 for QEC.Distillation.HH18Protocol.hh18DepthYieldFactor_succ_actualStageRun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T20:34:57.129788+00:00
-- url     : https://prove2.me/submissions/597d0f53-f86d-44fa-bfd9-6d5e30969c27

import Definitions.hex_e3.hex_1c.Def_QEC_Distillation_LowOverheadProtocol_Core_OutputHandoff
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_49.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Core_Protocol
import Theorems.hex_4b.hex_13.Thm_QEC_Distillation_HH18Protocol_hh18ActualStageRun_successProbability
import Theorems.hex_80.hex_14.Thm_QEC_Distillation_HH18Protocol_hh18DepthYieldFactor_succ

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Protocol
open Coding Semantics
open Coding.PauliSymplectic
open Semantics.Qubit
open scoped BigOperators
universe u
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Protocol.instProtocolClassicalDecidable
attribute [local instance] QEC.Distillation.HH18Protocol.instProtocolClassicalDecidable
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
open OneQubitMagic
namespace QEC.Distillation.HH18Protocol
theorem _root_.solution
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : hh18InitialSmallDomain epsilon) (depth : Nat) :
    (hh18DepthYieldFactor epsilon hsmall (depth + 1) : ℝ) =
      (hh18DepthYieldFactor epsilon hsmall depth : ℝ) *
        (hh18ActualStageRun epsilon hsmall depth).successProbability := by
  rw [hh18DepthYieldFactor_succ,
    hh18ActualStageRun_successProbability]
end QEC.Distillation.HH18Protocol
