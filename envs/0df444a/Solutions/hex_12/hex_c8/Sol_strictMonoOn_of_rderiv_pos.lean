-- Prove2me | solution 1 for strictMonoOn_of_rderiv_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:22:25.957679+00:00
-- url     : https://prove2.me/submissions/7de2efcf-94be-4ad1-a4e1-fc5ecfa86d62

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_72.hex_b4.Thm_monotoneOn_of_rderiv_nonneg

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
theorem _root_.solution {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hnn : ∀ x ∈ Ico a b, 0 ≤ f' x) (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) := by
  have hmono := monotoneOn_of_rderiv_nonneg hf hf' hnn
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hmono hx hy hxy.le) fun heq => ?_
  set z := (x + y) / 2
  have hz : z ∈ Ioo x y := ⟨by simp only [z]; linarith, by simp only [z]; linarith⟩
  have hzab : z ∈ Ioo a b := ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
  have hconst : ∀ t ∈ Icc x y, f t = f x := fun t ht =>
    le_antisymm (heq ▸ hmono ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩ hy ht.2)
      (hmono hx ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩ ht.1)
  have h0 : HasDerivWithinAt f 0 (Ici z) z := by
    have hc : HasDerivWithinAt (fun _ => f x) 0 (Ici z) z := hasDerivWithinAt_const _ _ _
    refine hc.congr_of_eventuallyEq ?_ (hconst z (Ioo_subset_Icc_self hz))
    have : Icc z y ∈ 𝓝[Ici z] z := Icc_mem_nhdsGE hz.2
    filter_upwards [this] with t ht
    exact hconst t ⟨hz.1.le.trans ht.1, ht.2⟩
  have := (uniqueDiffWithinAt_Ici z).eq_deriv _ (hf' z (Ioo_subset_Ico_self hzab)) h0
  exact (hpos z hzab).ne' this
