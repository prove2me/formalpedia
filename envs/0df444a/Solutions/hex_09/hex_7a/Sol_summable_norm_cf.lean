-- Prove2me | solution 1 for summable_norm_cf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:11:34.335454+00:00
-- url     : https://prove2.me/submissions/8e7e31fb-0bde-4c5b-a3ab-25e19360a1cb

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_41.hex_8a.Thm_cf_tail_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f f' : ℝ → ℂ} (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : f (2 * π) = f 0) {B : ℝ} (hB : ∀ θ, ‖f' θ‖ ≤ B) :
    Summable fun m => ‖cf f m‖ := by
  have h1 := (cf_tail_le hf hf' hper hB 0 one_pos).1
  have h2 : Summable fun m : ℤ => if m = 0 then ‖cf f m‖ else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun m hm => by simp_all
  refine (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  by_cases hm : m = 0
  · subst hm; simp
  · have : 0 < m.natAbs := Int.natAbs_pos.2 hm
    simp [hm, this]
