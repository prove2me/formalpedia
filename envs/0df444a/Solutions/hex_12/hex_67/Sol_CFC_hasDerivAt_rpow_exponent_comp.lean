-- Prove2me | solution 1 for CFC.hasDerivAt_rpow_exponent_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:41.798769+00:00
-- url     : https://prove2.me/submissions/0bc55058-1c51-4bc3-b856-8772eb65cd68

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Theorems.hex_1b.hex_7a.Thm_CFC_hasDerivAt_rpow_exponent

set_option autoImplicit true
open CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace CFC
theorem _root_.solution {a : B ℋ} (ha : IsStrictlyPositive a)
    {u : ℝ → ℝ} {u' α₀ : ℝ} (hu : HasDerivAt u u' α₀) :
    HasDerivAt (fun α => CFC.rpow a (u α)) (u' • (CFC.rpow a (u α₀) * CFC.log a)) α₀ :=
  (hasDerivAt_rpow_exponent ha (u α₀)).scomp α₀ hu
end CFC
