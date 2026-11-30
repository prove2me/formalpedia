-- Prove2me | Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:14:04.865199+00:00
-- url     : https://prove2.me/theorems/cba1d75e-f2fc-4b41-b5b6-6a682a19e88e
-- title:
--   Valuation Bound Add
-- statement:
--   Definitions and structural lemmas for Valuation Bound Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ValuationBoundAdd.lean

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
theorem geC_zero (g : ℝ) : Y.geC 0 g := by
  intro a b hb _
  rw [zero_pow hb.ne', zero_mul]
  exact Y.Oc.zero_mem
theorem geC_neg {x : Y.Kc} {g : ℝ} (h : Y.geC x g) : Y.geC (-x) g := by
  intro a b hb hab
  rw [neg_pow, mul_assoc]
  exact Y.Oc.mul_mem (Y.Oc.pow_mem (Y.Oc.neg_mem Y.Oc.one_mem) _) (h a b hb hab)
theorem geC_mul_Oc {x y : Y.Kc} {g : ℝ} (hx : Y.geC x g) (hy : y ∈ Y.Oc) : Y.geC (y * x) g := by
  intro a b hb hab
  rw [mul_pow, mul_assoc]
  exact Y.Oc.mul_mem (Y.Oc.pow_mem hy _) (hx a b hb hab)
theorem valuation_bound_add {x y : Y.Kc} {g : ℝ} (hy0 : y ≠ 0) (h : x / y ∈ Y.Oc) (hy : Y.geC y g) : Y.geC (x + y) g := by
  have e : x + y = (x / y + 1) * y := by
    field_simp
  rw [e]
  exact geC_mul_Oc Y hy (Y.Oc.add_mem h Y.Oc.one_mem)
theorem geC_add {x y : Y.Kc} {g : ℝ} (hx : Y.geC x g) (hy : Y.geC y g) : Y.geC (x + y) g := by
  by_cases hy0 : y = 0
  · rw [hy0, add_zero]
    exact hx
  by_cases hx0 : x = 0
  · rw [hx0, zero_add]
    exact hy
  rcases Y.Oc_val (x / y) with h | h
  · exact valuation_bound_add Y hy0 h hy
  · rw [add_comm]
    refine valuation_bound_add Y hx0 ?_ hx
    rw [inv_div] at h
    exact h
def geCgrp (g : ℝ) : AddSubgroup Y.Kc where
  carrier := {x | Y.geC x g}
  add_mem' := fun hx hy => geC_add Y hx hy
  zero_mem' := geC_zero Y g
  neg_mem' := fun hx => geC_neg Y hx
def RK (X : Sys p) : Subring X.G.Kf := (algebraMap X.G.O X.G.Kf).range
abbrev vpK (X : Sys p) : X.G.Kf := algebraMap X.G.O X.G.Kf X.vp
end Formalism.MainNotions.FormalGroupSystem.Pf


