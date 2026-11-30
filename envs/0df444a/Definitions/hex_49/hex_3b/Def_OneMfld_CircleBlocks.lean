-- Prove2me | Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
-- name    : OneMfld_CircleBlocks
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:39:14.104491+00:00
-- url     : https://prove2.me/theorems/493b32c1-658e-425d-928c-c8e246373b15
-- title:
--   Circle Blocks
-- statement:
--   Definitions and structural lemmas for Circle Blocks, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean

import Mathlib
set_option autoImplicit true
open Set
noncomputable section
def mobiusFun (c x : NNReal) : NNReal := x / (x + c * (1 - x))
lemma mobiusFun_strictMonoOn (c : NNReal) (hc : 0 < c) :
    StrictMonoOn (mobiusFun c) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hdx : 0 < x + c * (1 - x) := lt_of_lt_of_le hx.1 le_self_add
  have hdy : 0 < y + c * (1 - y) := lt_of_lt_of_le hy.1 le_self_add
  rw [mobiusFun, mobiusFun, div_lt_div_iff₀ hdx hdy]
  rw [← NNReal.coe_lt_coe]
  push_cast [NNReal.coe_sub hx.2.le, NNReal.coe_sub hy.2.le]
  have hc' : (0:ℝ) < c := hc
  have hxy' : (x:ℝ) < y := hxy
  nlinarith [mul_pos hc' (sub_pos.mpr hxy')]
lemma mobiusFun_mem (c : NNReal) (hc : 0 < c) {t : NNReal} (ht : t ∈ Ioo (0:NNReal) 1) :
    mobiusFun c t ∈ Ioo (0:NNReal) 1 := by
  have hden : 0 < t + c * (1 - t) := lt_of_lt_of_le ht.1 le_self_add
  refine ⟨div_pos ht.1 hden, ?_⟩
  rw [mobiusFun, div_lt_one hden]
  exact lt_add_of_pos_right t (mul_pos hc (tsub_pos_of_lt ht.2))
def mobiusOPH' (c : NNReal) (hc : 0 < c) :
    { e : OpenPartialHomeomorph NNReal NNReal //
      e.source = Ioo 0 1 ∧ e.target = Ioo 0 1 ∧
      (∀ x : NNReal, e.toFun x = mobiusFun c x) ∧
      (∀ t ∈ Ioo (0:NNReal) 1, e.toFun '' (Ioo 0 t) = Ioo 0 (mobiusFun c t)) ∧
      (∀ t ∈ Ioo (0:NNReal) 1, e.toFun '' (Ioo t 1) = Ioo (mobiusFun c t) 1) } := by
  have hc' : (0:ℝ) < c := hc
  -- the inverse function
  have hgmem : ∀ y ∈ Ioo (0:NNReal) 1, c * y / ((1 - y) + c * y) ∈ Ioo (0:NNReal) 1 := by
    intro y hy
    have hden : 0 < (1 - y) + c * y :=
      lt_of_lt_of_le (tsub_pos_of_lt hy.2) le_self_add
    exact ⟨div_pos (mul_pos hc hy.1) hden,
      (div_lt_one hden).mpr (lt_add_of_pos_left _ (tsub_pos_of_lt hy.2))⟩
  have hcoe_mobius : ∀ x : NNReal, x ≤ 1 →
      ((mobiusFun c x : NNReal) : ℝ) = (x:ℝ) / ((x:ℝ) + c * (1 - (x:ℝ))) := by
    intro x hx1
    rw [mobiusFun]
    push_cast [NNReal.coe_sub hx1]
    ring
  have hleft : ∀ x ∈ Ioo (0:NNReal) 1,
      c * mobiusFun c x / ((1 - mobiusFun c x) + c * mobiusFun c x) = x := by
    intro x hx
    have hfx := mobiusFun_mem c hc hx
    have hX0 : (0:ℝ) < x := hx.1
    have hX1 : (x:ℝ) < 1 := hx.2
    have hD : (0:ℝ) < (x:ℝ) + c * (1 - (x:ℝ)) := by nlinarith
    apply NNReal.coe_injective
    push_cast [NNReal.coe_sub hfx.2.le, hcoe_mobius x hx.2.le]
    have hkey : (1 - (x:ℝ) / ((x:ℝ) + c * (1 - (x:ℝ))))
        + c * ((x:ℝ) / ((x:ℝ) + c * (1 - (x:ℝ)))) = c / ((x:ℝ) + c * (1 - (x:ℝ))) := by
      field_simp
      ring
    rw [hkey]
    field_simp
  have hright : ∀ y ∈ Ioo (0:NNReal) 1,
      mobiusFun c (c * y / ((1 - y) + c * y)) = y := by
    intro y hy
    have hgy := hgmem y hy
    have hY0 : (0:ℝ) < y := hy.1
    have hY1 : (y:ℝ) < 1 := hy.2
    have hE : (0:ℝ) < (1 - (y:ℝ)) + c * (y:ℝ) := by nlinarith
    have hgy_coe : ((c * y / ((1 - y) + c * y) : NNReal) : ℝ)
        = c * (y:ℝ) / ((1 - (y:ℝ)) + c * (y:ℝ)) := by
      push_cast [NNReal.coe_sub hy.2.le]
      ring
    apply NNReal.coe_injective
    rw [hcoe_mobius _ hgy.2.le, hgy_coe]
    have hkey : c * (y:ℝ) / ((1 - (y:ℝ)) + c * (y:ℝ))
        + c * (1 - c * (y:ℝ) / ((1 - (y:ℝ)) + c * (y:ℝ)))
        = c / ((1 - (y:ℝ)) + c * (y:ℝ)) := by
      field_simp
      ring
    rw [hkey]
    field_simp
  refine ⟨{ toFun := mobiusFun c
            invFun := fun y => c * y / ((1 - y) + c * y)
            source := Ioo 0 1
            target := Ioo 0 1
            map_source' := fun x hx => mobiusFun_mem c hc hx
            map_target' := hgmem
            left_inv' := fun x hx => hleft x hx
            right_inv' := fun y hy => hright y hy
            open_source := isOpen_Ioo
            open_target := isOpen_Ioo
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ },
    rfl, rfl, fun x => rfl, ?_, ?_⟩
  · show ContinuousOn (fun x : NNReal => x / (x + c * (1 - x))) (Ioo 0 1)
    exact ContinuousOn.div continuousOn_id
      ((continuous_id.add (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn)
      (fun x hx => (lt_of_lt_of_le hx.1 le_self_add).ne')
  · exact ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
      (((continuous_const.sub continuous_id).add
        (continuous_const.mul continuous_id)).continuousOn)
      (fun y hy => (lt_of_lt_of_le (tsub_pos_of_lt hy.2) le_self_add).ne')
  · -- lower end-segment
    intro t ht
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∈ Ioo (0:NNReal) 1 := ⟨hx.1, hx.2.trans ht.2⟩
      exact ⟨(mobiusFun_mem c hc hx1).1, mobiusFun_strictMonoOn c hc hx1 ht hx.2⟩
    · intro hz
      have hz1 : z ∈ Ioo (0:NNReal) 1 := ⟨hz.1, hz.2.trans (mobiusFun_mem c hc ht).2⟩
      have hmem := hgmem z hz1
      refine ⟨c * z / ((1 - z) + c * z), ⟨hmem.1, ?_⟩, hright z hz1⟩
      by_contra hcon
      rw [not_lt] at hcon
      have := (mobiusFun_strictMonoOn c hc).monotoneOn ht hmem hcon
      rw [hright z hz1] at this
      exact absurd hz.2 (not_lt.mpr this)
  · -- upper end-segment
    intro t ht
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∈ Ioo (0:NNReal) 1 := ⟨ht.1.trans hx.1, hx.2⟩
      exact ⟨mobiusFun_strictMonoOn c hc ht hx1 hx.1, (mobiusFun_mem c hc hx1).2⟩
    · intro hz
      have hz1 : z ∈ Ioo (0:NNReal) 1 := ⟨lt_trans (mobiusFun_mem c hc ht).1 hz.1, hz.2⟩
      have hmem := hgmem z hz1
      refine ⟨c * z / ((1 - z) + c * z), ⟨?_, hmem.2⟩, hright z hz1⟩
      by_contra hcon
      rw [not_lt] at hcon
      have := (mobiusFun_strictMonoOn c hc).monotoneOn hmem ht hcon
      rw [hright z hz1] at this
      exact absurd hz.1 (not_lt.mpr this)
def affineNNRealOPH (k d : ℝ) (hk : 0 < k) :
    { e : OpenPartialHomeomorph NNReal ℝ //
      e.source = Ioo 0 1 ∧ e.target = Ioo d (d + k) ∧
      ∀ x : NNReal, e.toFun x = k * (x : ℝ) + d } := by
  refine ⟨{ toFun := fun x => k * (x : ℝ) + d
            invFun := fun y => Real.toNNReal ((y - d) / k)
            source := Ioo 0 1
            target := Ioo d (d + k)
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := isOpen_Ioo
            open_target := isOpen_Ioo
            continuousOn_toFun :=
              ((continuous_const.mul NNReal.continuous_coe).add continuous_const).continuousOn
            continuousOn_invFun :=
              (continuous_real_toNNReal.comp
                ((continuous_id.sub continuous_const).div_const k)).continuousOn },
    rfl, rfl, fun x => rfl⟩
  · intro x hx
    have hx0 : (0:ℝ) < x := hx.1
    have hx1 : (x:ℝ) < 1 := hx.2
    constructor
    · nlinarith
    · nlinarith
  · intro y hy
    exact ⟨Real.toNNReal_pos.mpr (div_pos (sub_pos.mpr hy.1) hk),
      Real.toNNReal_lt_one.mpr ((div_lt_one hk).mpr (by linarith [hy.2]))⟩
  · intro x _
    show Real.toNNReal ((k * (x:ℝ) + d - d) / k) = x
    have h : (k * (x:ℝ) + d - d) / k = (x:ℝ) := by
      field_simp
      ring
    rw [h, Real.toNNReal_coe]
  · intro y hy
    show k * ((Real.toNNReal ((y - d) / k) : NNReal) : ℝ) + d = y
    rw [Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hy.1.le) hk.le)]
    field_simp
    ring
section AddCircleArith
end AddCircleArith
end


