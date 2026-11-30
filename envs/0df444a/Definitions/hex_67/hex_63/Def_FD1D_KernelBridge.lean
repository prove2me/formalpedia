-- Prove2me | Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
-- name    : FD1D_KernelBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:31:34.529084+00:00
-- url     : https://prove2.me/theorems/67635dff-c32c-4352-acc0-d255c9f6ab9b
-- title:
--   Kernel Bridge
-- statement:
--   Definitions and structural lemmas for Kernel Bridge, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/KernelBridge.lean

import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
set_option autoImplicit true
namespace FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]
def product (μ : FiniteLaw α) (ν : FiniteLaw β) :
    FiniteLaw (α × β) where
  mass p := μ.mass p.1 * ν.mass p.2
  mass_nonneg p := mul_nonneg (μ.mass_nonneg p.1) (ν.mass_nonneg p.2)
  sum_mass := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum,
      μ.sum_mass, ν.sum_mass, one_mul]
end FiniteLaw
namespace FiniteKernel
variable {α : Type*} [Fintype α]
end FiniteKernel
end
end FD1D


