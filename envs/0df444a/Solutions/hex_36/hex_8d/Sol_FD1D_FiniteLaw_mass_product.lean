-- Prove2me | solution 1 for FD1D.FiniteLaw.mass_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:00.487709+00:00
-- url     : https://prove2.me/submissions/fb75f0ef-a6fe-4288-9030-d3f88f097f48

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
theorem _root_.solution (μ : FiniteLaw α) (ν : FiniteLaw β) (x : α) (y : β) :
    (μ.product ν).mass (x, y) = μ.mass x * ν.mass y :=
  rfl
end FD1D.FiniteLaw
