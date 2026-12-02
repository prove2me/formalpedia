-- Prove2me | solution 1 for QuantumChannel.traceOutRight_le_traceOutRight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:12.184474+00:00
-- url     : https://prove2.me/submissions/9c20dd87-a103-4c71-92dd-6483f1328613

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Theorems.hex_0e.hex_8c.Thm_QuantumChannel_cp_traceOutRight
import Theorems.hex_f8.hex_3a.Thm_QuantumChannel_isPositiveMap_of_cp


set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    {X Y : L (E ⊗[ℂ] F)} (hXY : X ≤ Y) :
    traceOutRight (ℋ₂ := E) (ℋ₃ := F) X ≤ traceOutRight (ℋ₂ := E) (ℋ₃ := F) Y := by
  have hpos : 0 ≤ traceOutRight (ℋ₂ := E) (ℋ₃ := F) (Y - X) :=
    isPositiveMap_of_cp (traceOutRight (ℋ₂ := E) (ℋ₃ := F))
      (cp_traceOutRight (stdOrthonormalBasis ℂ F))
      (Y - X) (sub_nonneg.mpr hXY)
  rw [map_sub] at hpos
  exact sub_nonneg.mp hpos
end QuantumChannel
