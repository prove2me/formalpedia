-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.memKernelSequence_const_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:32:23.253761+00:00
-- url     : https://prove2.me/submissions/03b3a601-36e1-4bd5-b418-42c77d455e6b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_9e.hex_a6.Thm_Auto_aux_inductPositiveTerms_memW0ConstMulNonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {r : ℕ}
    (M : KernelSequence r) (hM : MemKernelSequence r M) (c : ℝ) (hc : 0 ≤ c) :
    MemKernelSequence r (fun j y => c * M j y) := by
  intro j
  exact memW0ConstMulNonneg (hM j) c hc
end Auto.aux_inductPositiveTerms
