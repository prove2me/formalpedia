-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.restriction_inherits_conditioning
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:49:42.368283+00:00
-- url     : https://prove2.me/submissions/c3dfa960-40b8-432a-9250-d3fbbfc14c48

import Theorems.hex_d1.hex_5a.Thm_ChenCapacityTerminals_Exact_Batch_restriction_cut_and_size

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Batch

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (q : V) (C N : Finset V) (hq : q ∉ C) (hCN : C ⊆ N) (b : V → ℕ)
    (hb : ∀ v ∈ C, 1 + (arcs.filter fun e => hd e = v).card ≤ b v) (η : ℝ)
    -- D is conditioned at rate η for the mass b
    (hcond : ∀ X ⊆ N, η * (X.sum fun v => (b v : ℝ)) ≤
      arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) :
    -- the restriction D|C (arcs with heads in C, external tails redirected to q) is conditioned
    -- at the same rate for the surviving masses ...
    (∀ X ⊆ C, η * (X.sum fun v => (b v : ℝ)) ≤
      (arcs.filter fun e => hd e ∈ C).sum fun e =>
        if (if tl e ∈ C then tl e else q) ∉ X ∧ hd e ∈ X then c e else 0) ∧
    -- ... and has size at most 1 + b(C)
    C.card + 1 + (arcs.filter fun e => hd e ∈ C).card ≤ 1 + ∑ v ∈ C, b v := by
  obtain ⟨hcut, hsize⟩ := restriction_cut_and_size arcs tl hd c q C hq b hb
  refine ⟨fun X hX => ?_, hsize⟩
  rw [hcut X hX]
  exact hcond X (hX.trans hCN)
