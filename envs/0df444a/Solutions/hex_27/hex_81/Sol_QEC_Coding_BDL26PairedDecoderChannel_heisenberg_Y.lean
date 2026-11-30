-- Prove2me | solution 1 for QEC.Coding.BDL26PairedDecoderChannel.heisenberg_Y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T19:12:08.390483+00:00
-- url     : https://prove2.me/submissions/d6de60bf-81e7-452d-9e90-a8a38c5144a2

import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
import Definitions.hex_56.hex_28.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BareLogicalPair
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Theorems.hex_ca.hex_f4.Thm_QEC_Coding_BDL26BareLogicalPair_logicalZ_normalizer


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderChannel
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators TensorProduct
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderChannel._p2m_local_instance_c895a38b5b_28
attribute [local instance] QEC.Coding.BDL26PairedDecoderChannel._p2m_local_instance_c895a38b5b_29
namespace QEC.Coding.BDL26PairedDecoderChannel
theorem _root_.solution : heisenberg S n (bareY S n) = dressedY S n := by
  rw [bareY, map_smul, heisenberg_mul_normalizers S n _ _
    (BDL26BareLogicalPair.logicalX_normalizer S (n+2))
    (BDL26BareLogicalPair.logicalZ_normalizer S (n+2))]
  rfl
end QEC.Coding.BDL26PairedDecoderChannel
