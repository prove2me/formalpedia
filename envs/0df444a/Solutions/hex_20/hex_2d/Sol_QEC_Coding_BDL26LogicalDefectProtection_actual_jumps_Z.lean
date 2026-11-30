-- Prove2me | solution 1 for QEC.Coding.BDL26LogicalDefectProtection.actual_jumps_Z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T21:43:24.763457+00:00
-- url     : https://prove2.me/submissions/228bc8a3-c31d-426b-aea1-ac0cae729985

import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_17.hex_f8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundedRateDavies
import Definitions.hex_ae.hex_7a.Def_QEC_Coding_Core_Duality
import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Theorems.hex_fa.hex_49.Thm_QEC_Coding_BDL26LogicalDefectProtection_projector_hamiltonian
import Theorems.hex_68.hex_ec.Thm_QEC_Coding_BDL26LogicalDefectProtection_actual_XYZ_protected
import Theorems.hex_ca.hex_f4.Thm_QEC_Coding_BDL26BareLogicalPair_logicalZ_normalizer
import Theorems.hex_9f.hex_c4.Thm_QEC_Coding_BDL26PairedDecoderPhase_dressed_commute_hamiltonian
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm
import Theorems.hex_41.hex_39.Thm_QEC_Semantics_Davies_hamiltonianJump_protected


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalDefectProtection
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26LogicalDefectProtection._p2m_local_instance_6c2d909602_23
attribute [local instance] QEC.Coding.BDL26LogicalDefectProtection._p2m_local_instance_6c2d909602_24
namespace QEC.Coding.BDL26LogicalDefectProtection
theorem _root_.solution
    (rate : BDL26CSSDaviesLocality.CouplingIndex S (n+2) → BDL26CSSDaviesLocality.Frequency S (n+2) → ℝ) :
    JumpProtected (BDL26BoundedRateDavies.jump S (n+2) rate)
      (BDL26PairedDecoderChannel.dressedZ S n) (protectedProjector S n) := by
  apply Davies.hamiltonianJump_protected
  · exact (dressed_commute_hamiltonian S n _ (BDL26BareLogicalPair.logicalZ_normalizer S (n+2))).symm
  · exact projector_hamiltonian S n
  · intro qa
    exact (actual_XYZ_protected S n qa.1 qa.2).2
end QEC.Coding.BDL26LogicalDefectProtection
