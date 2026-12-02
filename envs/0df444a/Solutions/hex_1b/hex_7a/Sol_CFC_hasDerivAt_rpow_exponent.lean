-- Prove2me | solution 1 for CFC.hasDerivAt_rpow_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:37.975101+00:00
-- url     : https://prove2.me/submissions/2bb16363-6a95-4f8b-a913-f60f16c61760

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Theorems.hex_ea.hex_7e.Thm_CFC_rpow_eq_normedSpace_exp_smul_log

set_option autoImplicit true
open CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace CFC
theorem _root_.solution {a : B ℋ} (ha : IsStrictlyPositive a) (s₀ : ℝ) :
    HasDerivAt (fun s => CFC.rpow a s) (CFC.rpow a s₀ * CFC.log a) s₀ := by
  simp only [rpow_eq_normedSpace_exp_smul_log ha]
  exact hasDerivAt_exp_smul_const (CFC.log a) s₀
end CFC
