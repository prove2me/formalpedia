-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvStrictRuinClockStableNearZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:19:40.939762+00:00
-- url     : https://prove2.me/submissions/3ab495c4-6bdf-4406-8116-761ca4e18274

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Tactic.Linarith

open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal Classical
set_option autoImplicit false

/-- A strict jump through zero fixes the first negative crossing
    clock at all sufficiently small positive reserve levels. -/
theorem solution (f : ℝ≥0 → ℝ) :
    let X : ℝ≥0 → Unit → ℝ := fun t _ => f t
    let τ := tauMinus X 0 ()
    (∀ t : ℝ≥0, τ = (t : WithTop ℝ≥0) → 0 < t ∧ f t < 0) →
    ∃ e : ℝ, 0 < e ∧ ∀ x : ℝ, 0 ≤ x → x < e → tauMinus X (-x) () = τ := by
  intro X τ h
  have hmono (x : ℝ) (hx : 0 ≤ x) : τ ≤ tauMinus X (-x) () := by
    unfold tauMinus τ
    apply sInf_le_sInf
    rintro t ⟨u, hu, rfl, hX⟩
    exact ⟨u,hu,rfl,hX.trans_le (neg_nonpos.mpr hx)⟩
  by_cases htop : τ = ⊤
  · refine ⟨1,one_pos,fun x hx _ => le_antisymm ?_ (hmono x hx)⟩
    rw [htop]
    exact le_top
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨ht0, hft⟩ := h t ht.symm
    refine ⟨-f t,neg_pos.mpr hft,fun x hx hxe => le_antisymm ?_ (hmono x hx)⟩
    rw [← ht]
    unfold tauMinus
    exact sInf_le ⟨t,ht0,rfl,(show f t < -x by linarith)⟩
