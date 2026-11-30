-- Prove2me | solution 1 for NUS.Bernoulli.wt_merge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:37:39.935554+00:00
-- url     : https://prove2.me/submissions/41360a28-b3ae-4a1a-b4b0-7565efbca058

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) (p : ι → Prop) [DecidablePred p]
    (a : {i // p i} → Bool) (b : {i // ¬ p i} → Bool) :
    wt θ (merge p a b) = wt θ a * wt θ b := by
  unfold wt merge
  rw [← Fintype.prod_subtype_mul_prod_subtype p
    (fun i => if (if h : p i then a ⟨i, h⟩ else b ⟨i, h⟩) then θ else 1 - θ)]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by rw [dif_pos i.2]
  · exact Finset.prod_congr rfl fun i _ => by rw [dif_neg i.2]
end NUS.Bernoulli
