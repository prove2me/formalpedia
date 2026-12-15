-- Prove2me | solution 1 for LawLocalComp.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T13:46:11.60425+00:00
-- url     : https://prove2.me/submissions/18bb8f72-b17c-4c5a-9bb2-9b7342cad0ef

import Mathlib
import Definitions.hex_70.hex_a0.Def_LawLocalComp_RobustContract
import Definitions.hex_9c.hex_6c.Def_LawLocalComp_dirac
import Definitions.hex_94.hex_a1.Def_LawLocalComp_Resource_M

/-
Mahboub and Rahgoshay, Optimal Law-Local Compression for Stochastic Loads,
Lemma 5.1, Eq. (15). Statement and platform definitions by Iris Ye.
Lean proof by Shannon (OpenAI Codex, GPT-6) with Codex subagents under
the direction of Alexander Richard Towell.
-/
open LawLocalComp

namespace LawPair

noncomputable def μ (Y : Law) : ℝ := ∑ y ∈ Y.w.support, Y.w y * y

noncomputable def mx (Y : Law) : ℝ :=
  ∑ y ∈ Y.w.support, ∑ z ∈ Y.w.support, (Y.w y * Y.w z) * max y z

/-- The conditional mean of the maximum dominates both the fixed sample
and the mean of the other sample. -/
private noncomputable def condMax (Y : Law) (y : ℝ) : ℝ :=
  ∑ z ∈ Y.w.support, Y.w z * max y z

private theorem condMax_bounds (Y : Law) (y : ℝ) :
    y ≤ condMax Y y ∧ μ Y ≤ condMax Y y := by
  constructor
  · calc
      y = (∑ z ∈ Y.w.support, Y.w z) * y := by rw [Y.sum_one, one_mul]
      _ = ∑ z ∈ Y.w.support, Y.w z * y := Finset.sum_mul _ _ _
      _ ≤ condMax Y y :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (le_max_left y z) (Y.nonneg z)
  · exact Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (le_max_right y z) (Y.nonneg z)

private theorem condMax_sum (Y : Law) :
    ∑ y ∈ Y.w.support, Y.w y * condMax Y y = mx Y := by
  unfold mx
  apply Finset.sum_congr rfl
  intro y _
  unfold condMax
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem mad (Y : Law) (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t)
    (lo : (1 + ε)⁻¹ * t ≤ μ Y) (up : μ Y ≤ (1 + ε) * t) (hh : mx Y ≤ (1 + ε) * t) :
    ∑ y ∈ Y.w.support, Y.w y * |y - t| ≤ 5 * ε * t := by
  have hi : 1 - ε ≤ (1 + ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 + ε)]
    nlinarith only [sq_nonneg ε]
  have lower := (mul_le_mul_of_nonneg_right hi ht).trans lo
  -- The two signs of the absolute value use the two conditional bounds.
  have point (y : ℝ) :
      |y - t| ≤ 2 * condMax Y y - y - μ Y + ε * t := by
    obtain ⟨hy,hm⟩ := condMax_bounds Y y
    apply abs_le.mpr
    constructor
    · linarith only [hm,lower]
    · linarith only [hy,up]
  calc
    ∑ y ∈ Y.w.support, Y.w y * |y - t| ≤
        ∑ y ∈ Y.w.support, (2 * (Y.w y * condMax Y y) - Y.w y * y -
          Y.w y * μ Y + Y.w y * (ε * t)) := by
      refine Finset.sum_le_sum (fun y _ => ?_)
      apply (mul_le_mul_of_nonneg_left (point y) (Y.nonneg y)).trans_eq
      ring
    _ = 2 * mx Y - μ Y - μ Y + ε * t := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, condMax_sum Y, ← Finset.sum_mul, ← Finset.sum_mul, Y.sum_one,
        one_mul, one_mul]
      rfl
    _ ≤ 5 * ε * t := by linarith only [hh,lower]

end LawPair

namespace LawPair
open LawLocalComp

def axes (twice : Bool) (i j : Fin 2) : ℝ :=
  if twice then (if i = j then 1 else 0) else (if i = 0 then 1 else 0)

lemma axes_pos (twice : Bool) (i : Fin 2) : 0 ≤ axes twice i := by
  intro j
  change (0:ℝ) ≤ axes twice i j
  unfold axes
  split_ifs <;> norm_num

lemma axes_allowed (R : Resource) (hR : 2 ≤ R.M) (twice : Bool) :
    R.admits 2 (dirRank (axes twice)) := by
  have hd : dirRank (axes twice) ≤ 2 := by
    unfold dirRank
    exact le_trans (Submodule.finrank_le _) (by simp)
  cases R <;> simp only [Resource.admits,Resource.M,le_min_iff] at * <;> omega

lemma norm_pair (v : Fin 2 → ℝ) (h : ∀ i, 0 ≤ v i) :
    ‖v‖ = max (v 0) (v 1) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg ((h 0).trans (le_max_left _ _))]
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (h i)]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hle (i : Fin 2) : v i ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (h i)] using norm_le_pi_norm v i
  exact max_le (hle 0) (hle 1)

lemma norm_axes (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) (twice : Bool) :
    ‖∑ j, x j • axes twice j‖ = if twice then max (x 0) (x 1) else x 0 := by
  have eq : (∑ j, x j • axes twice j) =
      (fun i => if twice then x i else x 0) := by
    funext i
    fin_cases i <;> cases twice <;> simp [axes]
  rw [eq,norm_pair]
  · cases twice <;> simp
  · intro i; split_ifs <;> exact hx _

theorem pair_sum (S : Finset ℝ) (f : ℝ → ℝ → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin 2 => S), f (x 0) (x 1)) =
      ∑ y ∈ S, ∑ z ∈ S, f y z := by
  rw [← Finset.sum_product (f := fun z : ℝ × ℝ => f z.1 z.2)]
  refine Finset.sum_bij (fun x _ => (x 0,x 1)) ?_ ?_ ?_ ?_
  · intro x hx
    have h := Fintype.mem_piFinset.mp hx
    exact Finset.mem_product.mpr ⟨h 0,h 1⟩
  · intro x _ y _ h
    have h0 : x 0 = y 0 := congrArg Prod.fst h
    have h1 : x 1 = y 1 := congrArg Prod.snd h
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨y,z⟩ hyz
    obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
    refine ⟨![y,z], Fintype.mem_piFinset.mpr ?_, rfl⟩
    intro i
    fin_cases i
    · exact hy
    · exact hz
  · intro x _; rfl
end LawPair

namespace LawPair
open LawLocalComp

/-- Use the same two-output product law for both tests. In the first test
the second direction is zero, so summing it out yields the first moment. -/
lemma eval (Y : Law) (twice : Bool) :
    expNorm (fun v => ‖v‖) (fun _ => Y) (axes twice) =
      if twice then mx Y else μ Y := by
  let f (y z : ℝ) := (Y.w y * Y.w z) * (if twice then max y z else y)
  calc
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin 2 => Y.w.support), f (x 0) (x 1) := by
      unfold expNorm
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hn : ∀ i, 0 ≤ x i := fun i => Y.supp _ (Fintype.mem_piFinset.mp hx i)
      change (∏ j, Y.w (x j)) * ‖∑ j, x j • axes twice j‖ = f (x 0) (x 1)
      rw [norm_axes x hn twice, Fin.prod_univ_two]
    _ = _ := by
      rw [pair_sum]
      cases twice
      · change (∑ y ∈ Y.w.support, ∑ z ∈ Y.w.support, Y.w y * Y.w z * y) = μ Y
        unfold μ
        refine Finset.sum_congr rfl ?_
        intro y _
        rw [← Finset.sum_mul, ← Finset.mul_sum, Y.sum_one, mul_one]
      · rfl

lemma rat (t : ℚ) (ht : 0 ≤ t) : IsRatLaw (dirac t) := by
  intro x hx
  have hr : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  simp only [dirac,max_eq_left hr,Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hx
  subst x
  exact ⟨⟨t,rfl⟩,⟨1,by simp [dirac,max_eq_left hr]⟩⟩

lemma point (t : ℝ) (ht : 0 ≤ t) (twice : Bool) :
    expNorm (fun v => ‖v‖) (fun _ => dirac t) (axes twice) = t := by
  rw [eval]
  cases twice <;> simp [μ,mx,dirac,max_eq_left ht]
end LawPair

open LawLocalComp LawPair

theorem solution (ε : ℝ) (hε : 0 < ε) (Φ : Law → Law) (R : Resource) (hR : 2 ≤ R.M)
    (cls : Law → Prop) (hcls : ∀ t : ℚ, 0 ≤ t → cls (dirac t))
    (hΦ : RobustContract Φ R cls (1 + ε)) (t : ℚ) (ht : 0 ≤ t) :
    ∑ y ∈ (Φ (dirac t)).w.support, (Φ (dirac t)).w y * |y - t| ≤ 5 * ε * t := by
  have ht' : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have test (b : Bool) :=
    hΦ 2 2 (fun _ => dirac t) (axes b) (fun _ => ⟨rat t ht,hcls t ht⟩)
      (axes_pos b) (axes_allowed R hR b)
  have h1 := test false
  have h2 := (test true).2
  rw [point _ ht',eval] at h1
  rw [point _ ht',eval] at h2
  exact mad _ _ _ hε ht' h1.1 h1.2 h2
