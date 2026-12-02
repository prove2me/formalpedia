-- Prove2me | solution 1 for LocalDOvS.SUS.case_I
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:44.035343+00:00
-- url     : https://prove2.me/submissions/3cb1b087-9d93-455d-922b-7633a4d749bf

import Mathlib
import Definitions.hex_d2.hex_59.Def_LocalDOvS_SUS_DiscConvex

set_option autoImplicit false

open LocalDOvS.SUS

private theorem a179_right_step (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b + 1 ≤ N)
    (hfab : f a ≤ f b) : f b ≤ f (b + 1) := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    have hprev : f b ≤ f (b + 1) := by
      by_cases heq : a = b
      · simpa only [heq] using hfab
      · have hab' : a < b := by omega
        by_cases hval : f a ≤ f b
        · exact ih a ha hab' (by omega) hval
        · linarith
    have hconv := hf (b + 1) (by omega) hb
    simp only [Nat.add_sub_cancel] at hconv
    linarith

private theorem a179_right_le (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f)
    (x y z : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hyz : y ≤ z) (hz : z ≤ N)
    (hval : f x ≤ f y) : f y ≤ f z := by
  induction z, hyz using Nat.le_induction with
  | base => exact le_rfl
  | succ z hyz ih =>
    have hzN : z ≤ N := by omega
    have hyzval := ih hzN
    exact hyzval.trans
      (a179_right_step N f hf x z hx (lt_of_lt_of_le hxy hyz) hz (hval.trans hyzval))

private theorem a179_reflect_convex (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f) :
    DiscConvex N (fun k => f (N + 1 - k)) := by
  intro k hk hkN
  have h1 : N + 1 - (k + 1) = (N + 1 - k) - 1 := by omega
  have h2 : N + 1 - (k - 1) = (N + 1 - k) + 1 := by omega
  have hh := hf (N + 1 - k) (by omega) (by omega)
  dsimp only
  rw [h1, h2]
  linarith

theorem solution (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f) (x y : ℕ)
    (hx : x ∈ Finset.Icc 1 N) (hy : y ∈ Finset.Icc 1 N) (hxy : f x ≤ f y) :
    (x < y → ∀ z ∈ Finset.Icc 1 N, y ≤ z → f y ≤ f z ∧ f x ≤ f y) ∧
    (y < x → ∀ z ∈ Finset.Icc 1 N, z ≤ y → f y ≤ f z ∧ f x ≤ f y) := by
  obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hy1, hyN⟩ := Finset.mem_Icc.mp hy
  constructor
  · intro hlt z hz hyz
    exact ⟨a179_right_le N f hf x y z hx1 hlt hyz (Finset.mem_Icc.mp hz).2 hxy, hxy⟩
  · intro hlt z hz hzy
    obtain ⟨hz1, hzN⟩ := Finset.mem_Icc.mp hz
    have hxx : N + 1 - (N + 1 - x) = x := by omega
    have hyy : N + 1 - (N + 1 - y) = y := by omega
    have hzz : N + 1 - (N + 1 - z) = z := by omega
    refine ⟨?_, hxy⟩
    have hh := a179_right_le N (fun k => f (N + 1 - k)) (a179_reflect_convex N f hf)
      (N + 1 - x) (N + 1 - y) (N + 1 - z) (by omega) (by omega) (by omega) (by omega)
      (by simpa only [hxx, hyy] using hxy)
    simpa only [hyy, hzz] using hh

