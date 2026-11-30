-- Prove2me | solution 1 for GlobalTheory.ModularLattice.cancel_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:14:23.718524+00:00
-- url     : https://prove2.me/submissions/131f6f60-f95b-43fe-a8ce-4a1f38d7327c

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Theorems.hex_f3.hex_d7.Thm_P2M_GlobalTheory_ModularLattice_add_mem__f2c84bc6e1e5
import Theorems.hex_87.hex_a8.Thm_GlobalTheory_ModularLattice_one_mem_mul_inv
import Theorems.hex_a8.hex_7b.Thm_GlobalTheory_ModularLattice_mul_inv_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ModularLattice
theorem _root_.solution {A b : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) {z : E} (h : ∀ t ∈ b, t * z ∈ A * b) : z ∈ A := by
  have key : ∀ r ∈ b * b⁻¹, r * z ∈ A := by
    intro r hr
    refine FractionalIdeal.mul_induction_on (C := fun r => r * z ∈ A) hr (fun t ht u hu => ?_) (fun x y hx hy => ?_)
    · have := mul_inv_mem hb (h t ht) hu
      rwa [show u * (t * z) = t * u * z by ring] at this
    · rw [add_mul]; exact add_mem' A hx hy
  simpa using key 1 (one_mem_mul_inv hb)
end GlobalTheory.ModularLattice
