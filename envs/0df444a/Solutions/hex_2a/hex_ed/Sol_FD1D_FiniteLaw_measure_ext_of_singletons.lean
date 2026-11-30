-- Prove2me | solution 1 for FD1D.FiniteLaw.measure_ext_of_singletons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:34.546942+00:00
-- url     : https://prove2.me/submissions/d7cf02e4-6f23-4008-9b32-1b901d13df51

import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge

set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]
namespace FD1D.FiniteLaw
theorem _root_.solution [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α}
    (h : ∀ x, μ ({x} : Set α) = ν ({x} : Set α)) :
    μ = ν :=
  Measure.ext_of_singleton h
end FD1D.FiniteLaw
