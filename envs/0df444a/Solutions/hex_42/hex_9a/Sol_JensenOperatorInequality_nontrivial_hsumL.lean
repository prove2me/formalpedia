-- Prove2me | solution 1 for JensenOperatorInequality.nontrivial_hsumL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:46:44.135613+00:00
-- url     : https://prove2.me/submissions/a459a9eb-b3f3-4fa2-901e-ddafa68b7cf3

import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal

set_option autoImplicit true
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_46
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_47
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_306
omit [CompleteSpace ℋ]
namespace JensenOperatorInequality
theorem _root_.solution : Nontrivial (QuantumState.B (HSum ℋ)) := by
  infer_instance
end JensenOperatorInequality
