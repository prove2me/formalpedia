-- Prove2me | solution 1 for QuantumState.continuous_re_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:53.652188+00:00
-- url     : https://prove2.me/submissions/29cc76f3-6287-49a7-a84a-1731153f429e

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv

set_option autoImplicit true
open QuantumState
universe v
variable {ℋ : Type v} [Qudit ℋ]
namespace QuantumState
theorem _root_.solution :
    Continuous (fun X : B ℋ =>
      (Tr (X : L ℋ)).re) := by
  simpa [reTraceMulLeft] using
    (reTraceMulLeft (1 : B ℋ)).toContinuousLinearMap.continuous
end QuantumState
