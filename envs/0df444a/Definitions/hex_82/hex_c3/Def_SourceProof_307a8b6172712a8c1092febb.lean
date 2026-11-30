-- Prove2me | Definitions.hex_82.hex_c3.Def_SourceProof_307a8b6172712a8c1092febb
-- name    : SourceProof_307a8b6172712a8c1092febb
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:23.979507+00:00
-- url     : https://prove2.me/theorems/82c38674-da78-45f9-9525-a4321153d345
-- title:
--   Strict lower bounds for finite infima
-- statement:
--   Strict lower bounds for finite infima. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/FiniteInf.lean#L57-L61

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed


@[expose] public section

variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

namespace Set
namespace Finite
theorem _root_.Prove2MeSourceProof.h_307a8b6172712a8c1092febb {α ι : Type*} [CompleteLinearOrder α]
    {s : Set ι} {f : ι → α} (h : s.Nonempty) (hs : s.Finite) {a : α} :
    a < ⨅ i ∈ s, f i ↔ ∀ x ∈ s, a < f x := by
  rw [Set.Finite.lt_ciInf_iff hs]
  simpa
end Finite
end Set


