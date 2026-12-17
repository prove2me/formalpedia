-- Prove2me | solution 1 for Lu2026OA.thm_dm
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:32:53.903468+00:00
-- url     : https://prove2.me/submissions/3c29c795-f36f-4b8d-ad30-825b04d6a51d

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

open Lu2026OA

namespace A_LuAdm

def Good (s : ℕ) (x : ZMod (3 * s)) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ 2 * k < 3 * s ∧ (x = k ∨ x = -k)

lemma good_neg {s : ℕ} {x : ZMod (3 * s)} (h : Good s x) : Good s (-x) := by
  obtain ⟨k, h1, h2, h3 | h3⟩ := h
  · exact ⟨k, h1, h2, Or.inr (by rw [h3])⟩
  · exact ⟨k, h1, h2, Or.inl (by rw [h3, neg_neg])⟩

lemma good_int {s : ℕ} (a : ℤ) (h : (1 ≤ a ∧ 2 * a < 3 * (s : ℤ)) ∨ (1 ≤ -a ∧ -2 * a < 3 * (s : ℤ))) :
    Good s (a : ZMod (3 * s)) := by
  rcases h with h | h
  · refine ⟨a.toNat, by omega, by omega, Or.inl ?_⟩
    have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
    rw [← this]; push_cast; rfl
  · refine ⟨(-a).toNat, by omega, by omega, Or.inr ?_⟩
    have : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have h' : a = -(((-a).toNat : ℕ) : ℤ) := by omega
    conv_lhs => rw [h']
    push_cast; rfl

lemma good_ne_zero {s : ℕ} {x : ZMod (3 * s)} (h : Good s x) : x ≠ 0 := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have hk : (k : ZMod (3 * s)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  rcases h3 with h3 | h3
  · rwa [h3]
  · rw [h3]; exact neg_ne_zero.mpr hk

lemma ne_zero_good {s : ℕ} (hs : s % 2 = 1) (y : ZMod (3 * s)) (hy : y ≠ 0) : Good s y := by
  have : NeZero (3 * s) := ⟨by omega⟩
  have hv : y.val < 3 * s := ZMod.val_lt y
  have hv0 : y.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have hy' : y = (y.val : ZMod (3 * s)) := (ZMod.natCast_zmod_val y).symm
  by_cases hc : 2 * y.val < 3 * s
  · exact ⟨y.val, by omega, hc, Or.inl hy'⟩
  · refine ⟨3 * s - y.val, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hv.le, ZMod.natCast_self]
    rw [hy']; simp


lemma odd_of_cop {s : ℕ} (hcop : Nat.Coprime s 6) : s % 6 = 1 ∨ s % 6 = 5 := by
  have h2 : ¬ 2 ∣ s := fun h => by
    have := Nat.dvd_gcd h (by norm_num : 2 ∣ 6); rw [hcop] at this; norm_num at this
  have h3 : ¬ 3 ∣ s := fun h => by
    have := Nat.dvd_gcd h (by norm_num : 3 ∣ 6); rw [hcop] at this; norm_num at this
  omega

lemma C_fst (s : ℕ) : (Cquad s).1 = 0 := by
  unfold Cquad; split_ifs <;> simp [mkQ]

lemma P_good (s : ℕ) (hs : 5 ≤ s) (hodd : s % 2 = 1) :
    ∀ q ∈ Pset s, (q ≠ Cquad s → Good s q.1) ∧ Good s q.2.1 ∧ Good s q.2.2.1 := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  intro q hq
  unfold Pset at hq
  split_ifs at hq with h1
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc] at hq
    rcases hq with ⟨j, hj, rfl⟩ | rfl | rfl
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun h => absurd ?_ h, good_int _ (by omega), good_int _ (by omega)⟩
      unfold Cquad; rw [if_pos h1]
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc] at hq
    rcases hq with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun _ => good_int _ (by omega), good_int _ (by omega), good_int _ (by omega)⟩
    · refine ⟨fun h => absurd ?_ h, good_int _ (by omega), good_int _ (by omega)⟩
      unfold Cquad; rw [if_neg h1]

lemma mem_H (s : ℕ) (q : Quad (ZMod (3 * s))) : q ∈ Hset s ↔
    q = rho s (Cquad s) ∨ (q ∈ Pset s ∧ q ≠ Cquad s) ∨
    (∃ q' ∈ Pset s, q' ≠ Cquad s ∧ rho s q' = q) ∨
    (∃ q' ∈ Pset s, q' ≠ Cquad s ∧ rho s (rho s q') = q) := by
  unfold Hset
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (((h | ⟨h1, h2⟩) | ⟨q', ⟨h1, h2⟩, h3⟩) | ⟨q', ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨q', h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨q', h2, h1, h3⟩))
  · rintro (h | ⟨h1, h2⟩ | ⟨q', h1, h2, h3⟩ | ⟨q', h1, h2, h3⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨h2, h1⟩))
    · exact Or.inl (Or.inr ⟨q', ⟨h2, h1⟩, h3⟩)
    · exact Or.inr ⟨q', ⟨h2, h1⟩, h3⟩

lemma H_good (s : ℕ) (hs : 5 ≤ s) (hodd : s % 2 = 1) : ∀ q ∈ Hset s, Good s q.1 := by
  intro q hq
  rw [mem_H] at hq
  rcases hq with rfl | ⟨h1, h2⟩ | ⟨q', h1, h2, rfl⟩ | ⟨q', h1, h2, rfl⟩
  · have hC : Cquad s ∈ Pset s := by
      unfold Cquad Pset; split_ifs <;> simp
    exact (P_good s hs hodd _ hC).2.1
  · exact (P_good s hs hodd _ h1).1 h2
  · exact (P_good s hs hodd _ h1).2.1
  · exact (P_good s hs hodd _ h1).2.2


lemma cast_eq {n : ℕ} {a : ℤ} {k : ℕ} (h : a = k) : (a : ZMod n) = k := by rw [h]; simp
lemma cast_eq_neg {n : ℕ} {a : ℤ} {k : ℕ} (h : a = -k) : (a : ZMod n) = -k := by rw [h]; simp

lemma ne_C {s : ℕ} {q : Quad (ZMod (3 * s))} (h : q.1 ≠ 0) : q ≠ Cquad s := by
  rintro rfl; exact h (C_fst s)

lemma memH0 {s : ℕ} {q : Quad (ZMod (3 * s))} (hq : q ∈ Pset s) (h : q.1 ≠ 0) : q ∈ Hset s :=
  (mem_H s q).2 (Or.inr (Or.inl ⟨hq, ne_C h⟩))
lemma memH1 {s : ℕ} {q : Quad (ZMod (3 * s))} (hq : q ∈ Pset s) (h : q.1 ≠ 0) :
    rho s q ∈ Hset s :=
  (mem_H s _).2 (Or.inr (Or.inr (Or.inl ⟨q, hq, ne_C h, rfl⟩)))
lemma memH2 {s : ℕ} {q : Quad (ZMod (3 * s))} (hq : q ∈ Pset s) (h : q.1 ≠ 0) :
    rho s (rho s q) ∈ Hset s :=
  (mem_H s _).2 (Or.inr (Or.inr (Or.inr ⟨q, hq, ne_C h, rfl⟩)))
lemma memHC (s : ℕ) : rho s (Cquad s) ∈ Hset s := (mem_H s _).2 (Or.inl rfl)

lemma P1j {s : ℕ} (h1 : s % 6 = 1) (j : ℕ) (hj : 2 ≤ j ∧ j ≤ (s - 1) / 2) :
    mkQ s (j : ℤ) ((j : ℤ) + (((s - 1) / 2 : ℕ) : ℤ)) ((j : ℤ) + 2 * (((s - 1) / 2 : ℕ) : ℤ))
      ((s : ℤ) * (j : ℤ)) ∈ Pset s := by
  unfold Pset; rw [if_pos h1]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simp; omega, rfl⟩)

lemma P1D {s : ℕ} (h1 : s % 6 = 1) :
    mkQ s 1 (-3 * (((s - 1) / 2 : ℕ) : ℤ) - 1) (-2 * (((s - 1) / 2 : ℕ) : ℤ) - 1)
      (2 * (((s - 1) / 2 : ℕ) : ℤ) + 1) ∈ Pset s := by
  unfold Pset; rw [if_pos h1]; simp

lemma P5j {s : ℕ} (h5 : ¬ s % 6 = 1) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ (s - 1) / 2 - 2) :
    mkQ s (j : ℤ) ((j : ℤ) - 2 * (((s - 1) / 2 : ℕ) : ℤ) - 2)
      ((j : ℤ) + 2 * (((s - 1) / 2 : ℕ) : ℤ) + 2) (-(s : ℤ) * (j : ℤ)) ∈ Pset s := by
  unfold Pset; rw [if_neg h5]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simp; omega, rfl⟩)

lemma P5E1 {s : ℕ} (h5 : ¬ s % 6 = 1) :
    mkQ s (-(((s - 1) / 2 : ℕ) : ℤ) - 3) (((s - 1) / 2 : ℕ) : ℤ)
      (-(((s - 1) / 2 : ℕ) : ℤ) - 2) 0 ∈ Pset s := by
  unfold Pset; rw [if_neg h5]; simp

lemma P5E2 {s : ℕ} (h5 : ¬ s % 6 = 1) :
    mkQ s (-3 * (((s - 1) / 2 : ℕ) : ℤ) - 1) (1 - (((s - 1) / 2 : ℕ) : ℤ))
      (-(((s - 1) / 2 : ℕ) : ℤ) - 1) (2 * (((s - 1) / 2 : ℕ) : ℤ) + 1) ∈ Pset s := by
  unfold Pset; rw [if_neg h5]; simp

lemma H_cover (s : ℕ) (hs : 5 ≤ s) (h6 : s % 6 = 1 ∨ s % 6 = 5) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : 2 * k < 3 * s) : ∃ q ∈ Hset s, q.1 = (k : ZMod (3 * s)) ∨ q.1 = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  rcases h6 with h1 | h5
  · by_cases c1 : k = 1
    · refine ⟨_, memH0 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inl (cast_eq (by omega))
    by_cases c2 : k ≤ m
    · refine ⟨_, memH0 (P1j h1 k (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inl (cast_eq (by omega))
    by_cases c3 : k = m + 1
    · refine ⟨_, memHC s, ?_⟩
      unfold Cquad; rw [if_pos h1]
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    by_cases c4 : k ≤ 2 * m
    · refine ⟨_, memH1 (P1j h1 (k - m) (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    by_cases c5 : k = 2 * m + 1
    · refine ⟨_, memH2 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c6 : k ≤ 3 * m
    · refine ⟨_, memH2 (P1j h1 (k - 2 * m) (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    · refine ⟨_, memH1 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
  · have h5' : ¬ s % 6 = 1 := by omega
    by_cases c1 : k ≤ m - 2
    · refine ⟨_, memH0 (P5j h5' k (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inl (cast_eq (by omega))
    by_cases c2 : k = m - 1
    · refine ⟨_, memH1 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c3 : k = m
    · refine ⟨_, memH1 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    by_cases c4 : k = m + 1
    · refine ⟨_, memH2 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c5 : k = m + 2
    · refine ⟨_, memH2 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c6 : k = m + 3
    · refine ⟨_, memH0 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c7 : k ≤ 2 * m + 1
    · refine ⟨_, memH1 (P5j h5' (2 * m + 2 - k) (by omega))
        (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c8 : k = 2 * m + 2
    · refine ⟨_, memHC s, ?_⟩
      unfold Cquad; rw [if_neg h5']
      simp only [mkQ, rho]; exact Or.inr (cast_eq_neg (by omega))
    by_cases c9 : k ≤ 3 * m
    · refine ⟨_, memH2 (P5j h5' (k - 2 * m - 2) (by omega))
        (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ, rho]; exact Or.inl (cast_eq (by omega))
    · refine ⟨_, memH0 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
      simp only [mkQ]; exact Or.inr (cast_eq_neg (by omega))


lemma zcast {s : ℕ} {A : ℤ} {k : ℕ} (ε c : ℤ) (h : A = ε * k + 3 * s * c) :
    (A : ZMod (3 * s)) = (ε : ZMod (3 * s)) * k := by
  have h3 : ((3 * s : ℕ) : ZMod (3 * s)) = 0 := ZMod.natCast_self _
  rw [h]; push_cast at h3 ⊢; linear_combination (c : ZMod (3 * s)) * h3

lemma form3 {G : Type*} [AddCommGroup G] (q : Quad G) : form 3 q = q.2.2.2 + q.1 + q.2.1 + q.2.2.1 := rfl
lemma form10 {G : Type*} [AddCommGroup G] (q : Quad G) : form 10 q = q.2.2.2 - q.1 - q.2.1 - q.2.2.1 := rfl
lemma form7 {G : Type*} [AddCommGroup G] (q : Quad G) : form 7 q = q.2.2.2 - q.1 + q.2.1 + q.2.2.1 := rfl
lemma form6 {G : Type*} [AddCommGroup G] (q : Quad G) : form 6 q = q.2.2.2 + q.1 - q.2.1 - q.2.2.1 := rfl

lemma e7_1_0 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memHC s, ?_⟩
  unfold Cquad; rw [if_pos h1]
  have hk' : (-1) * (k:ℤ) = (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((m:ℤ) + 1) + (1) * (-(m:ℤ) - 1) + (1) * (0) + (0) + 1 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_1 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) := ⟨(((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (3) * (m:ℤ) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_2 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) := ⟨(((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (5) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_3 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) ≤ (m:ℤ) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) := ⟨(((1) * (k:ℤ) - (1) * (m:ℤ) - (-1))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_4 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-2)) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-2)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-2)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-2)) := ⟨(((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-2))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (3) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_5 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-1)) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-1)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-1)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-1)) := ⟨(((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-1))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (5) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_6 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((1) * (k:ℤ) - (1) * (m:ℤ) - (0)) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (0)) ≤ (m:ℤ) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (0)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (1) * (m:ℤ) - (0)) := ⟨(((1) * (k:ℤ) - (1) * (m:ℤ) - (0))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (7) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_7 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-1)) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-1)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-1)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-1)) := ⟨(((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-1))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (3) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_8 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (0)) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (0)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (0)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (0)) := ⟨(((-1) * (k:ℤ) - (-1) * (m:ℤ) - (0))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (5) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_9 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((1) * (k:ℤ) - (1) * (m:ℤ) - (1)) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (1)) ≤ (m:ℤ) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (1)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (1) * (m:ℤ) - (1)) := ⟨(((1) * (k:ℤ) - (1) * (m:ℤ) - (1))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (7) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_10 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (3) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH0 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (m:ℤ) + (-2) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * (1) + (1) * (-3 * (m:ℤ) - 1) + (1) * (-2 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 0 * (s:ℤ)) (k := k) (1) (-(1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_11 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH1 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (5) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-3 * (m:ℤ) - 1) + (1) * (-2 * (m:ℤ) - 1) + (1) * (1) + (2 * (m:ℤ) + 1) + 1 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_1_12 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH2 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (5) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-2 * (m:ℤ) - 1) + (1) * (1) + (1) * (-3 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 2 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

set_option maxHeartbeats 4000000 in
lemma cov7_1 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · have hc : (2 ≤ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0) ∨
      (2 ≤ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-1)) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-1)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-1)) % 3 = 1) ∨
      (2 ≤ ((1) * (k:ℤ) - (1) * (m:ℤ) - (1)) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (1)) ≤ (m:ℤ) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (1)) % 3 = 2) ∨
      (-1) * (k:ℤ) = (-1) * (m:ℤ) := by omega
    rcases hc with hc | hc | hc | hc
    · exact e7_1_1 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_5 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_9 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_11 s hs h1 m hmdef k hk1 hk2 hc
  · have hc : (-1) * (k:ℤ) = (-1) ∨
      (2 ≤ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 1) ∨
      (2 ≤ ((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) ≤ (m:ℤ) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 2) ∨
      (2 ≤ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-1)) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-1)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-1)) % 3 = 0) ∨
      (1) * (k:ℤ) = (3) * (m:ℤ) + (1) := by omega
    rcases hc with hc | hc | hc | hc | hc
    · exact e7_1_0 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_2 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_3 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_7 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_10 s hs h1 m hmdef k hk1 hk2 hc
  · have hc : (2 ≤ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-2)) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-2)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-2)) % 3 = 0) ∨
      (2 ≤ ((1) * (k:ℤ) - (1) * (m:ℤ) - (0)) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (0)) ≤ (m:ℤ) ∧ ((1) * (k:ℤ) - (1) * (m:ℤ) - (0)) % 3 = 2) ∨
      (2 ≤ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (0)) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (0)) ≤ (m:ℤ) ∧ ((-1) * (k:ℤ) - (-1) * (m:ℤ) - (0)) % 3 = 1) ∨
      (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) := by omega
    rcases hc with hc | hc | hc | hc
    · exact e7_1_4 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_6 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_8 s hs h1 m hmdef k hk1 hk2 hc
    · exact e7_1_12 s hs h1 m hmdef k hk1 hk2 hc

lemma e6_1_0 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-2) * (m:ℤ)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memHC s, ?_⟩
  unfold Cquad; rw [if_pos h1]
  have hk' : (-1) * (k:ℤ) = (4) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((m:ℤ) + 1) + (-1) * (-(m:ℤ) - 1) + (-1) * (0) + (0) + 1 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_1 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) ∧ ((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) := ⟨(((3) * (m:ℤ) + (3) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (-3) * (m:ℤ) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_2 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) ∧ ((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) := ⟨(((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (-1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_3 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) ∧ ((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) := ⟨(((1) * (m:ℤ) + (2) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_4 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((1) * (m:ℤ) + (1) - (1) * (k:ℤ)) ∧ ((1) * (m:ℤ) + (1) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((1) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (m:ℤ) + (1) - (1) * (k:ℤ)) := ⟨(((1) * (m:ℤ) + (1) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_5 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((3) * (m:ℤ) + (2) - (1) * (k:ℤ)) ∧ ((3) * (m:ℤ) + (2) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((3) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((3) * (m:ℤ) + (2) - (1) * (k:ℤ)) := ⟨(((3) * (m:ℤ) + (2) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (3) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_6 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (m:ℤ) + (0) - (-1) * (k:ℤ)) ∧ ((-1) * (m:ℤ) + (0) - (-1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((-1) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (m:ℤ) + (0) - (-1) * (k:ℤ)) := ⟨(((-1) * (m:ℤ) + (0) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (5) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_7 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((-1) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) ∧ ((-1) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((-1) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) := ⟨(((-1) * (m:ℤ) + (-1) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (5) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_8 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((1) * (m:ℤ) + (0) - (1) * (k:ℤ)) ∧ ((1) * (m:ℤ) + (0) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((1) * (m:ℤ) + (0) - (1) * (k:ℤ)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (m:ℤ) + (0) - (1) * (k:ℤ)) := ⟨(((1) * (m:ℤ) + (0) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (7) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_9 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (2 ≤ ((3) * (m:ℤ) + (1) - (1) * (k:ℤ)) ∧ ((3) * (m:ℤ) + (1) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((3) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((3) * (m:ℤ) + (1) - (1) * (k:ℤ)) := ⟨(((3) * (m:ℤ) + (1) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (9) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_10 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH0 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (7) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * (1) + (-1) * (-3 * (m:ℤ) - 1) + (-1) * (-2 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 0 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_11 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (3) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH1 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-3 * (m:ℤ) - 1) + (-1) * (-2 * (m:ℤ) - 1) + (-1) * (1) + (2 * (m:ℤ) + 1) + 1 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_1_12 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (-1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH2 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * (-2 * (m:ℤ) - 1) + (-1) * (1) + (-1) * (-3 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 2 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

set_option maxHeartbeats 4000000 in
lemma cov6_1 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · have hc : (-1) * (k:ℤ) = (-2) * (m:ℤ) ∨
      (2 ≤ ((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) ∧ ((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0) ∨
      (2 ≤ ((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) ∧ ((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 1) ∨
      (2 ≤ ((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) ∧ ((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 2) := by omega
    rcases hc with hc | hc | hc | hc
    · exact e6_1_0 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_1 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_2 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_3 s hs h1 m hmdef k hk1 hk2 hc
  · have hc : (2 ≤ ((1) * (m:ℤ) + (1) - (1) * (k:ℤ)) ∧ ((1) * (m:ℤ) + (1) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((1) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0) ∨
      (2 ≤ ((3) * (m:ℤ) + (2) - (1) * (k:ℤ)) ∧ ((3) * (m:ℤ) + (2) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((3) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 1) ∨
      (2 ≤ ((-1) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) ∧ ((-1) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((-1) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0) ∨
      (1) * (k:ℤ) = (1) * (m:ℤ) + (1) ∨
      (1) * (k:ℤ) = (3) * (m:ℤ) + (1) := by omega
    rcases hc with hc | hc | hc | hc | hc
    · exact e6_1_4 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_5 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_7 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_10 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_11 s hs h1 m hmdef k hk1 hk2 hc
  · have hc : (2 ≤ ((-1) * (m:ℤ) + (0) - (-1) * (k:ℤ)) ∧ ((-1) * (m:ℤ) + (0) - (-1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((-1) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 2) ∨
      (2 ≤ ((1) * (m:ℤ) + (0) - (1) * (k:ℤ)) ∧ ((1) * (m:ℤ) + (0) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((1) * (m:ℤ) + (0) - (1) * (k:ℤ)) % 3 = 1) ∨
      (2 ≤ ((3) * (m:ℤ) + (1) - (1) * (k:ℤ)) ∧ ((3) * (m:ℤ) + (1) - (1) * (k:ℤ)) ≤ (m:ℤ) ∧ ((3) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 2) ∨
      (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) := by omega
    rcases hc with hc | hc | hc | hc
    · exact e6_1_6 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_8 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_9 s hs h1 m hmdef k hk1 hk2 hc
    · exact e6_1_12 s hs h1 m hmdef k hk1 hk2 hc

lemma e3_1_0 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memHC s, ?_⟩
  unfold Cquad; rw [if_pos h1]
  have hk' : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((m:ℤ) + 1) + (1) * (-(m:ℤ) - 1) + (1) * (0) + (0) + 1 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_1 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) := ⟨((((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (3) * (m:ℤ) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_2 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) := ⟨((((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (5) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_3 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) := ⟨((((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (5) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_4 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) := ⟨((((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((1) * b - (-2)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_5 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) := ⟨((((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_6 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) := ⟨((((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (5) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_7 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) := ⟨((((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (5) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_8 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) := ⟨((((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((1) * b - (-2)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_9 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) := ⟨((((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_10 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) := ⟨((((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (9) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + (m:ℤ)) + (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((1) * b - (-2)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_11 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) := ⟨((((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((1) * b - (-2)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_12 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) := ⟨((((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_13 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) := ⟨((((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (9) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((1) * b - (-2)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_14 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) := ⟨((((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (11) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((1) * b - (-2)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_15 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) := ⟨((((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (11) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ)) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((1) * b - (-2)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_16 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-3) * (m:ℤ)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH0 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (m:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (1) + (1) * (-3 * (m:ℤ) - 1) + (1) * (-2 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 0 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_17 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH1 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-3 * (m:ℤ) - 1) + (1) * (-2 * (m:ℤ) - 1) + (1) * (1) + (2 * (m:ℤ) + 1) + 1 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_1_18 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH2 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-2 * (m:ℤ) - 1) + (1) * (1) + (1) * (-3 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 2 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

set_option maxHeartbeats 4000000 in
lemma cov3_1 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have hm9 : m % 9 = 0 ∨ m % 9 = 3 ∨ m % 9 = 6 := by omega
  rcases hm9 with hm9 | hm9 | hm9
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e3_1_13 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_16 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_0 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_3 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_8 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (2) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_6 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_9 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_18 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e3_1_1 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e3_1_11 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_15 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e3_1_5 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_14 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 2) := by omega
      rcases hc with hc
      · exact e3_1_10 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc
      · exact e3_1_4 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_7 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 0) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_2 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_12 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_17 s hs h1 m hmdef k hk1 hk2 hc
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e3_1_13 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_16 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e3_1_11 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_15 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 0) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_2 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_12 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_17 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e3_1_1 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc
      · exact e3_1_4 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_7 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (2) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_6 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_9 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_18 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 2) := by omega
      rcases hc with hc
      · exact e3_1_10 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_0 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_3 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_8 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e3_1_5 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_14 s hs h1 m hmdef k hk1 hk2 hc
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e3_1_13 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_16 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc
      · exact e3_1_4 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_7 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e3_1_5 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_14 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e3_1_1 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_0 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_3 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_8 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 0) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_2 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_12 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_17 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-3) * (m:ℤ) - (-3)) / 3) % 3 = 2) := by omega
      rcases hc with hc
      · exact e3_1_10 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-5) * (m:ℤ) - (-4)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e3_1_11 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_15 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) % 3 = 0 ∧ 2 ≤ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) ∧ (((-1) * (k:ℤ) - (-1) * (m:ℤ) - (-2)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) % 3 = 0 ∧ 2 ≤ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) ∧ (((1) * (k:ℤ) - (1) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (2) := by omega
      rcases hc with hc | hc | hc
      · exact e3_1_6 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_9 s hs h1 m hmdef k hk1 hk2 hc
      · exact e3_1_18 s hs h1 m hmdef k hk1 hk2 hc

lemma e10_1_0 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memHC s, ?_⟩
  unfold Cquad; rw [if_pos h1]
  have hk' : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((m:ℤ) + 1) + (-1) * (-(m:ℤ) - 1) + (-1) * (0) + (0) + 1 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_1 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) := ⟨((((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (-3) * (m:ℤ) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_2 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) := ⟨((((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (-1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_3 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) := ⟨((((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (-1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_4 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) := ⟨((((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_5 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) := ⟨((((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_6 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) := ⟨((((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (-1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_7 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) := ⟨((((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (-1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_8 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) := ⟨((((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_9 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) := ⟨((((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_10 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) := ⟨((((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (3) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + (m:ℤ)) + (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + ((s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_11 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) := ⟨((((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_12 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) := ⟨((((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_13 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) := ⟨((((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (3) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_14 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) := ⟨((((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (5) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_15 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) := ⟨((((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P1j h1 j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (5) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ)) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) + (m:ℤ)) + ((s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_16 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (-1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH0 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (1) + (-1) * (-3 * (m:ℤ) - 1) + (-1) * (-2 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 0 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_17 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (3) * (m:ℤ)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH1 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (9) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-3 * (m:ℤ) - 1) + (-1) * (-2 * (m:ℤ) - 1) + (-1) * (1) + (2 * (m:ℤ) + 1) + 1 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_1_18 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  refine ⟨_, memH2 (P1D h1) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (11) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (-1) * (-2 * (m:ℤ) - 1) + (-1) * (1) + (-1) * (-3 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 2 * (s:ℤ)) (k := k) (-1) (-(-2)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

set_option maxHeartbeats 4000000 in
lemma cov10_1 (s : ℕ) (hs : 5 ≤ s) (h1 : s % 6 = 1) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have hm9 : m % 9 = 0 ∨ m % 9 = 3 ∨ m % 9 = 6 := by omega
  rcases hm9 with hm9 | hm9 | hm9
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e10_1_13 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_17 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_0 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_3 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_8 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_2 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_12 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_18 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e10_1_1 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc
      · exact e10_1_4 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_7 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_1_5 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_14 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc
      · exact e10_1_10 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_1_11 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_15 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_6 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_9 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_16 s hs h1 m hmdef k hk1 hk2 hc
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e10_1_13 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_17 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc
      · exact e10_1_4 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_7 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_6 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_9 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_16 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e10_1_1 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_1_11 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_15 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_2 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_12 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_18 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc
      · exact e10_1_10 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_0 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_3 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_8 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_1_5 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_14 s hs h1 m hmdef k hk1 hk2 hc
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e10_1_13 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_17 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_1_11 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_15 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_1_5 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_14 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e10_1_1 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_0 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_3 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_8 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_6 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_9 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_16 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((3) * (m:ℤ) + (3) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc
      · exact e10_1_10 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((5) * (m:ℤ) + (4) - (1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc
      · exact e10_1_4 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_7 s hs h1 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((-1) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 2 ≤ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) ∧ (((1) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2) := by omega
      rcases hc with hc | hc | hc
      · exact e10_1_2 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_12 s hs h1 m hmdef k hk1 hk2 hc
      · exact e10_1_18 s hs h1 m hmdef k hk1 hk2 hc

lemma e7_5_0 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (2)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memHC s, ?_⟩
  unfold Cquad; rw [if_neg h5']
  have hk' : (1) * (k:ℤ) = (6) * (m:ℤ) + (5) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-2 * (m:ℤ) - 2) + (1) * (2 * (m:ℤ) + 2) + (1) * (0) + (0) + 1 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_1 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) := ⟨(((1) * (k:ℤ) - (0) * (m:ℤ) - (0))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_2 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) ≤ (m:ℤ) - 2 ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) := ⟨(((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_3 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) := ⟨(((1) * (k:ℤ) - (2) * (m:ℤ) - (1))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (-4) * (m:ℤ) + (-2) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_4 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((1) * (k:ℤ) - (0) * (m:ℤ) - (2)) ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (2)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (2)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (0) * (m:ℤ) - (2)) := ⟨(((1) * (k:ℤ) - (0) * (m:ℤ) - (2))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (6) * (m:ℤ) + (5) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_5 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (1)) ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (1)) ≤ (m:ℤ) - 2 ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (1)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (1)) := ⟨(((-1) * (k:ℤ) - (-2) * (m:ℤ) - (1))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (4) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_6 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((1) * (k:ℤ) - (2) * (m:ℤ) - (3)) ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (3)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (3)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (2) * (m:ℤ) - (3)) := ⟨(((1) * (k:ℤ) - (2) * (m:ℤ) - (3))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (2) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_7 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((1) * (k:ℤ) - (0) * (m:ℤ) - (-2)) ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (-2)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (-2)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (0) * (m:ℤ) - (-2)) := ⟨(((1) * (k:ℤ) - (0) * (m:ℤ) - (-2))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (-2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_8 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-3)) ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-3)) ≤ (m:ℤ) - 2 ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-3)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-3)) := ⟨(((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-3))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (j:ℤ) + (-2) * (m:ℤ) + (-3) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_9 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((1) * (k:ℤ) - (2) * (m:ℤ) - (-1)) ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (-1)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (-1)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((1) * (k:ℤ) - (2) * (m:ℤ) - (-1)) := ⟨(((1) * (k:ℤ) - (2) * (m:ℤ) - (-1))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (j:ℤ) + (-4) * (m:ℤ) + (-4) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_10 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH0 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * (-(m:ℤ) - 3) + (1) * ((m:ℤ)) + (1) * (-(m:ℤ) - 2) + (0) + 0 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_11 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-4)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-4) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((m:ℤ)) + (1) * (-(m:ℤ) - 2) + (1) * (-(m:ℤ) - 3) + (0) + 1 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_12 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (5) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-(m:ℤ) - 2) + (1) * (-(m:ℤ) - 3) + (1) * ((m:ℤ)) + (0) + 2 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_13 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-3) * (m:ℤ) + (-1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH0 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-3 * (m:ℤ) - 1) + (1) * (1 - (m:ℤ)) + (1) * (-(m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 0 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_14 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (-1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * (1 - (m:ℤ)) + (1) * (-(m:ℤ) - 1) + (1) * (-3 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 1 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e7_5_15 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-3) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-(m:ℤ) - 1) + (1) * (-3 * (m:ℤ) - 1) + (1) * (1 - (m:ℤ)) + (2 * (m:ℤ) + 1) + 2 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form7]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

set_option maxHeartbeats 4000000 in
lemma cov7_5 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s) :
    ∃ h ∈ Hset s, form 7 h = (k : ZMod (3 * s)) ∨ form 7 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · have hc : (1 ≤ ((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0) ∨
      (1 ≤ ((1) * (k:ℤ) - (2) * (m:ℤ) - (3)) ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (3)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (3)) % 3 = 2) ∨
      (1 ≤ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-3)) ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-3)) ≤ (m:ℤ) - 2 ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-3)) % 3 = 1) ∨
      (1) * (k:ℤ) = (1) * (m:ℤ) + (1) ∨
      (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-4) := by omega
    rcases hc with hc | hc | hc | hc | hc
    · exact e7_5_1 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_6 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_8 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_10 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_11 s hs h5 m hmdef k hk1 hk2 hc
  · have hc : (1 ≤ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) ≤ (m:ℤ) - 2 ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 1) ∨
      (1 ≤ ((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 2) ∨
      (1 ≤ ((1) * (k:ℤ) - (0) * (m:ℤ) - (-2)) ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (-2)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (-2)) % 3 = 0) ∨
      (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2) ∨
      (-1) * (k:ℤ) = (-3) * (m:ℤ) + (-1) ∨
      (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) := by omega
    rcases hc with hc | hc | hc | hc | hc | hc
    · exact e7_5_2 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_3 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_7 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_12 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_13 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_14 s hs h5 m hmdef k hk1 hk2 hc
  · have hc : (1) * (k:ℤ) = (2) ∨
      (1 ≤ ((1) * (k:ℤ) - (0) * (m:ℤ) - (2)) ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (2)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (0) * (m:ℤ) - (2)) % 3 = 0) ∨
      (1 ≤ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (1)) ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (1)) ≤ (m:ℤ) - 2 ∧ ((-1) * (k:ℤ) - (-2) * (m:ℤ) - (1)) % 3 = 1) ∨
      (1 ≤ ((1) * (k:ℤ) - (2) * (m:ℤ) - (-1)) ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (-1)) ≤ (m:ℤ) - 2 ∧ ((1) * (k:ℤ) - (2) * (m:ℤ) - (-1)) % 3 = 2) ∨
      (-1) * (k:ℤ) = (-3) * (m:ℤ) + (1) := by omega
    rcases hc with hc | hc | hc | hc | hc
    · exact e7_5_0 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_4 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_5 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_9 s hs h5 m hmdef k hk1 hk2 hc
    · exact e7_5_15 s hs h5 m hmdef k hk1 hk2 hc

lemma e6_5_0 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-2) * (m:ℤ) + (-3)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memHC s, ?_⟩
  unfold Cquad; rw [if_neg h5']
  have hk' : (-1) * (k:ℤ) = (-2) * (m:ℤ) + (-3) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-2 * (m:ℤ) - 2) + (-1) * (2 * (m:ℤ) + 2) + (-1) * (0) + (0) + 1 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_1 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) ∧ ((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) := ⟨(((0) * (m:ℤ) + (0) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_2 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) ∧ ((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) := ⟨(((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_3 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) ∧ ((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) := ⟨(((2) * (m:ℤ) + (1) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (-4) * (m:ℤ) + (-2) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_4 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((-2) * (m:ℤ) + (-3) - (-1) * (k:ℤ)) ∧ ((-2) * (m:ℤ) + (-3) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((-2) * (m:ℤ) + (-3) - (-1) * (k:ℤ)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-2) * (m:ℤ) + (-3) - (-1) * (k:ℤ)) := ⟨(((-2) * (m:ℤ) + (-3) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (-2) * (m:ℤ) + (-3) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_5 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((2) * (m:ℤ) + (-1) - (1) * (k:ℤ)) ∧ ((2) * (m:ℤ) + (-1) - (1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((2) * (m:ℤ) + (-1) - (1) * (k:ℤ)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((2) * (m:ℤ) + (-1) - (1) * (k:ℤ)) := ⟨(((2) * (m:ℤ) + (-1) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (-4) * (m:ℤ) + (-4) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_6 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((0) * (m:ℤ) + (-2) - (-1) * (k:ℤ)) ∧ ((0) * (m:ℤ) + (-2) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((0) * (m:ℤ) + (-2) - (-1) * (k:ℤ)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((0) * (m:ℤ) + (-2) - (-1) * (k:ℤ)) := ⟨(((0) * (m:ℤ) + (-2) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (-6) * (m:ℤ) + (-5) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_7 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((2) * (m:ℤ) + (3) - (1) * (k:ℤ)) ∧ ((2) * (m:ℤ) + (3) - (1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((2) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((2) * (m:ℤ) + (3) - (1) * (k:ℤ)) := ⟨(((2) * (m:ℤ) + (3) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (8) * (m:ℤ) + (6) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_8 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((0) * (m:ℤ) + (2) - (-1) * (k:ℤ)) ∧ ((0) * (m:ℤ) + (2) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((0) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((0) * (m:ℤ) + (2) - (-1) * (k:ℤ)) := ⟨(((0) * (m:ℤ) + (2) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (6) * (m:ℤ) + (5) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_9 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((0) * (m:ℤ) + (2) - (1) * (k:ℤ)) ∧ ((0) * (m:ℤ) + (2) - (1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((0) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((0) * (m:ℤ) + (2) - (1) * (k:ℤ)) := ⟨(((0) * (m:ℤ) + (2) - (1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-1) * (j:ℤ) + (6) * (m:ℤ) + (5) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_10 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1 ≤ ((-2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) ∧ ((-2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((-2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 2)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = ((-2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) := ⟨(((-2) * (m:ℤ) + (1) - (-1) * (k:ℤ))).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (j:ℤ) + (4) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_11 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH0 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-(m:ℤ) - 3) + (-1) * ((m:ℤ)) + (-1) * (-(m:ℤ) - 2) + (0) + 0 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_12 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (3)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (5) * (m:ℤ) + (6) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((m:ℤ)) + (-1) * (-(m:ℤ) - 2) + (-1) * (-(m:ℤ) - 3) + (0) + 1 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_13 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (-1) * (m:ℤ) + (3)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (5) * (m:ℤ) + (6) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((m:ℤ)) + (-1) * (-(m:ℤ) - 2) + (-1) * (-(m:ℤ) - 3) + (0) + 1 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_14 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-3) * (m:ℤ)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * (-(m:ℤ) - 2) + (-1) * (-(m:ℤ) - 3) + (-1) * ((m:ℤ)) + (0) + 2 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_15 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH0 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (m:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-3 * (m:ℤ) - 1) + (-1) * (1 - (m:ℤ)) + (-1) * (-(m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 0 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_16 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (2)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (7) * (m:ℤ) + (5) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * (1 - (m:ℤ)) + (-1) * (-(m:ℤ) - 1) + (-1) * (-3 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 1 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e6_5_17 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (3) * (m:ℤ) + (-1)) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (9) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * (-(m:ℤ) - 1) + (-1) * (-3 * (m:ℤ) - 1) + (-1) * (1 - (m:ℤ)) + (2 * (m:ℤ) + 1) + 2 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form6]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

set_option maxHeartbeats 4000000 in
lemma cov6_5 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s) :
    ∃ h ∈ Hset s, form 6 h = (k : ZMod (3 * s)) ∨ form 6 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · have hc : (1 ≤ ((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) ∧ ((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0) ∨
      (1 ≤ ((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) ∧ ((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 1) ∨
      (1 ≤ ((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) ∧ ((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 2) ∨
      (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-1) ∨
      (-1) * (k:ℤ) = (-3) * (m:ℤ) := by omega
    rcases hc with hc | hc | hc | hc | hc
    · exact e6_5_1 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_2 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_3 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_11 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_14 s hs h5 m hmdef k hk1 hk2 hc
  · have hc : (-1) * (k:ℤ) = (-2) * (m:ℤ) + (-3) ∨
      (1 ≤ ((-2) * (m:ℤ) + (-3) - (-1) * (k:ℤ)) ∧ ((-2) * (m:ℤ) + (-3) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((-2) * (m:ℤ) + (-3) - (-1) * (k:ℤ)) % 3 = 0) ∨
      (1 ≤ ((0) * (m:ℤ) + (-2) - (-1) * (k:ℤ)) ∧ ((0) * (m:ℤ) + (-2) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((0) * (m:ℤ) + (-2) - (-1) * (k:ℤ)) % 3 = 2) ∨
      (1 ≤ ((2) * (m:ℤ) + (3) - (1) * (k:ℤ)) ∧ ((2) * (m:ℤ) + (3) - (1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((2) * (m:ℤ) + (3) - (1) * (k:ℤ)) % 3 = 0) ∨
      (1 ≤ ((0) * (m:ℤ) + (2) - (1) * (k:ℤ)) ∧ ((0) * (m:ℤ) + (2) - (1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((0) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 1) ∨
      (1) * (k:ℤ) = (-1) * (m:ℤ) + (3) ∨
      (1) * (k:ℤ) = (1) * (m:ℤ) + (2) := by omega
    rcases hc with hc | hc | hc | hc | hc | hc | hc
    · exact e6_5_0 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_4 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_6 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_7 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_9 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_13 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_16 s hs h5 m hmdef k hk1 hk2 hc
  · have hc : (1 ≤ ((2) * (m:ℤ) + (-1) - (1) * (k:ℤ)) ∧ ((2) * (m:ℤ) + (-1) - (1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((2) * (m:ℤ) + (-1) - (1) * (k:ℤ)) % 3 = 1) ∨
      (1 ≤ ((0) * (m:ℤ) + (2) - (-1) * (k:ℤ)) ∧ ((0) * (m:ℤ) + (2) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((0) * (m:ℤ) + (2) - (-1) * (k:ℤ)) % 3 = 1) ∨
      (1 ≤ ((-2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) ∧ ((-2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) ≤ (m:ℤ) - 2 ∧ ((-2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 2) ∨
      (-1) * (k:ℤ) = (-1) * (m:ℤ) + (3) ∨
      (1) * (k:ℤ) = (1) * (m:ℤ) ∨
      (1) * (k:ℤ) = (3) * (m:ℤ) + (-1) := by omega
    rcases hc with hc | hc | hc | hc | hc | hc
    · exact e6_5_5 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_8 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_10 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_12 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_15 s hs h5 m hmdef k hk1 hk2 hc
    · exact e6_5_17 s hs h5 m hmdef k hk1 hk2 hc

lemma e3_5_0 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memHC s, ?_⟩
  unfold Cquad; rw [if_neg h5']
  have hk' : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-2 * (m:ℤ) - 2) + (1) * (2 * (m:ℤ) + 2) + (1) * (0) + (0) + 1 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_1 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) := ⟨((((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_2 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) := ⟨((((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_3 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) := ⟨((((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_4 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) := ⟨((((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (-4) * (m:ℤ) + (-2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_5 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) := ⟨((((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (-4) * (m:ℤ) + (-2) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_6 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) := ⟨((((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_7 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) := ⟨((((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_8 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) := ⟨((((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_9 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) := ⟨((((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_10 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) := ⟨((((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_11 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) := ⟨((((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (4) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_12 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) := ⟨((((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (4) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_13 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) := ⟨((((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (j:ℤ) + (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_14 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) := ⟨((((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_15 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) := ⟨((((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (j:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (1) * ((j:ℤ)) + (1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_16 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-5)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH0 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-5) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-(m:ℤ) - 3) + (1) * ((m:ℤ)) + (1) * (-(m:ℤ) - 2) + (0) + 0 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_17 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (1) * (m:ℤ) + (-4)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (1) * (m:ℤ) + (-4) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((m:ℤ)) + (1) * (-(m:ℤ) - 2) + (1) * (-(m:ℤ) - 3) + (0) + 1 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_18 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (-4)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (m:ℤ) + (-4) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * ((m:ℤ)) + (1) * (-(m:ℤ) - 2) + (1) * (-(m:ℤ) - 3) + (0) + 1 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_19 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (3) * (m:ℤ) + (-3)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (3) * (m:ℤ) + (-3) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-(m:ℤ) - 2) + (1) * (-(m:ℤ) - 3) + (1) * ((m:ℤ)) + (0) + 2 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_20 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-3) * (m:ℤ)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH0 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (m:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-3 * (m:ℤ) - 1) + (1) * (1 - (m:ℤ)) + (1) * (-(m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 0 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_21 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (1 - (m:ℤ)) + (1) * (-(m:ℤ) - 1) + (1) * (-3 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 1 * (s:ℤ)) (k := k) (-1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e3_5_22 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (2)) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (1) * (-(m:ℤ) - 1) + (1) * (-3 * (m:ℤ) - 1) + (1) * (1 - (m:ℤ)) + (2 * (m:ℤ) + 1) + 2 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form3]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

set_option maxHeartbeats 4000000 in
lemma cov3_5 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s) :
    ∃ h ∈ Hset s, form 3 h = (k : ZMod (3 * s)) ∨ form 3 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  have hm9 : m % 9 = 2 ∨ m % 9 = 5 ∨ m % 9 = 8 := by omega
  rcases hm9 with hm9 | hm9 | hm9
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e3_5_1 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_6 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_10 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_21 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (1) * (m:ℤ) + (-4) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_2 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_5 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_17 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) + (-3) := by omega
      rcases hc with hc | hc
      · exact e3_5_8 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_19 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 0) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (2) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_4 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_12 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_22 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 0) ∨
        (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_0 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_7 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_11 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e3_5_15 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_20 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-5) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-4) := by omega
      rcases hc with hc | hc | hc | hc
      · exact e3_5_3 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_13 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_16 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_18 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc
      · exact e3_5_9 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_14 s hs h5 m hmdef k hk1 hk2 hc
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e3_5_1 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-5) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-4) := by omega
      rcases hc with hc | hc | hc | hc
      · exact e3_5_3 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_13 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_16 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_18 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 0) ∨
        (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_0 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_7 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_11 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) + (-3) := by omega
      rcases hc with hc | hc
      · exact e3_5_8 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_19 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_6 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_10 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_21 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc
      · exact e3_5_9 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_14 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e3_5_15 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_20 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 0) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (2) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_4 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_12 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_22 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e3_5_2 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_5 s hs h5 m hmdef k hk1 hk2 hc
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e3_5_1 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 0) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (2) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_4 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_12 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_22 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc
      · exact e3_5_9 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_14 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) + (-3) := by omega
      rcases hc with hc | hc
      · exact e3_5_8 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_19 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-5) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-4) := by omega
      rcases hc with hc | hc | hc | hc
      · exact e3_5_3 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_13 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_16 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_18 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 1) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e3_5_2 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_5 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (0) * (m:ℤ) - (0)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e3_5_15 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_20 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-4) * (m:ℤ) - (-2)) / 3) % 3 = 0) ∨
        (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (1) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_6 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_10 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_21 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) % 3 = 0 ∧ 1 ≤ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) ≤ (m:ℤ) - 2 ∧ (((1) * (k:ℤ) - (2) * (m:ℤ) - (1)) / 3) % 3 = 0) ∨
        (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) % 3 = 0 ∧ 1 ≤ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) ≤ (m:ℤ) - 2 ∧ (((-1) * (k:ℤ) - (-2) * (m:ℤ) - (-1)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc | hc
      · exact e3_5_0 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_7 s hs h5 m hmdef k hk1 hk2 hc
      · exact e3_5_11 s hs h5 m hmdef k hk1 hk2 hc

lemma e10_5_0 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memHC s, ?_⟩
  unfold Cquad; rw [if_neg h5']
  have hk' : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * (-2 * (m:ℤ) - 2) + (-1) * (2 * (m:ℤ) + 2) + (-1) * (0) + (0) + 1 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_1 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) := ⟨((((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_2 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) := ⟨((((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_3 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) := ⟨((((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_4 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) := ⟨((((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (-4) * (m:ℤ) + (-2) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (-1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_5 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) := ⟨((((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH0 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (-4) * (m:ℤ) + (-2) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-(s:ℤ) * (j:ℤ)) + 0 * (s:ℤ)) (k := k) (1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_6 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) := ⟨((((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_7 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) := ⟨((((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_8 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) := ⟨((((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_9 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) := ⟨((((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_10 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) := ⟨((((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH1 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (-2) * (m:ℤ) + (-1) + (6 * (m:ℤ) + 3) * (1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-(s:ℤ) * (j:ℤ)) + 1 * (s:ℤ)) (k := k) (1) ((-1) * b - (1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_11 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) := ⟨((((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (4) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((-1) * b - (-1)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_12 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 0)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) := ⟨((((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 0 := ⟨((j:ℤ) - 0) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (4) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_13 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) := ⟨((((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_14 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) := ⟨((((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 1 := ⟨((j:ℤ) - 1) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (-3) * (j:ℤ) + (2) * (m:ℤ) + (1) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_15 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j:ℤ) = (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) := ⟨((((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3)).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (j:ℤ) = 3 * b + 2 := ⟨((j:ℤ) - 2) / 3, by omega⟩
  refine ⟨_, memH2 (P5j h5' j (by omega)) (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (-3) * (j:ℤ) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * ((j:ℤ) + 2 * (m:ℤ) + 2) + (-1) * ((j:ℤ)) + (-1) * ((j:ℤ) - 2 * (m:ℤ) - 2) + (-(s:ℤ) * (j:ℤ)) + 2 * (s:ℤ)) (k := k) (-1) ((-1) * b - (0)) (by rw [hb] at hk' ⊢; rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_16 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (5)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH0 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (1) * (m:ℤ) + (5) + (6 * (m:ℤ) + 3) * (0) := by omega
  have e := zcast (s := s) (A := (-1) * (-(m:ℤ) - 3) + (-1) * ((m:ℤ)) + (-1) * (-(m:ℤ) - 2) + (0) + 0 * (s:ℤ)) (k := k) (1) (-(0)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_17 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-3) * (m:ℤ) + (3)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (3) * (m:ℤ) + (6) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * ((m:ℤ)) + (-1) * (-(m:ℤ) - 2) + (-1) * (-(m:ℤ) - 3) + (0) + 1 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_18 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (4)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (5) * (m:ℤ) + (7) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-(m:ℤ) - 2) + (-1) * (-(m:ℤ) - 3) + (-1) * ((m:ℤ)) + (0) + 2 * (s:ℤ)) (k := k) (-1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_19 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (-1) * (m:ℤ) + (4)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E1 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (5) * (m:ℤ) + (7) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-(m:ℤ) - 2) + (-1) * (-(m:ℤ) - 3) + (-1) * ((m:ℤ)) + (0) + 2 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_20 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (1) * (m:ℤ) + (-1)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH0 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (7) * (m:ℤ) + (2) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (-3 * (m:ℤ) - 1) + (-1) * (1 - (m:ℤ)) + (-1) * (-(m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 0 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_21 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (1) * (k:ℤ) = (3) * (m:ℤ)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH1 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (1) * (k:ℤ) = (9) * (m:ℤ) + (3) + (6 * (m:ℤ) + 3) * (-1) := by omega
  have e := zcast (s := s) (A := (-1) * (1 - (m:ℤ)) + (-1) * (-(m:ℤ) - 1) + (-1) * (-3 * (m:ℤ) - 1) + (2 * (m:ℤ) + 1) + 1 * (s:ℤ)) (k := k) (1) (-(-1)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  left; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

lemma e10_5_22 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (m : ℕ) (hmdef : m = (s - 1) / 2) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s)
    (hc : (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2)) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * m + 1 := by omega
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  refine ⟨_, memH2 (P5E2 h5') (good_ne_zero (good_int _ (by omega))), ?_⟩
  have hk' : (-1) * (k:ℤ) = (11) * (m:ℤ) + (4) + (6 * (m:ℤ) + 3) * (-2) := by omega
  have e := zcast (s := s) (A := (-1) * (-(m:ℤ) - 1) + (-1) * (-3 * (m:ℤ) - 1) + (-1) * (1 - (m:ℤ)) + (2 * (m:ℤ) + 1) + 2 * (s:ℤ)) (k := k) (-1) (-(-2)) (by rw [hsZ]; linear_combination (-1 : ℤ) * hk')
  right; rw [form10]; dsimp only [rho, mkQ]; try simp only [← hmdef]; push_cast at e ⊢; linear_combination e

set_option maxHeartbeats 4000000 in
lemma cov10_5 (s : ℕ) (hs : 5 ≤ s) (h5 : s % 6 = 5) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < 3 * s) :
    ∃ h ∈ Hset s, form 10 h = (k : ZMod (3 * s)) ∨ form 10 h = -(k : ZMod (3 * s)) := by
  have hm : s = 2 * ((s - 1) / 2) + 1 := by omega
  set m := (s - 1) / 2 with hmdef
  have hsZ : (s:ℤ) = 2 * (m:ℤ) + 1 := by omega
  have h5' : ¬ s % 6 = 1 := by omega
  have hm9 : m % 9 = 2 ∨ m % 9 = 5 ∨ m % 9 = 8 := by omega
  rcases hm9 with hm9 | hm9 | hm9
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e10_5_1 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_4 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_12 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_20 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (-1) * (m:ℤ) + (4) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_9 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_14 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_19 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) + (3) := by omega
      rcases hc with hc | hc
      · exact e10_5_8 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_17 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_6 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_10 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_22 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_0 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_7 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_11 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e10_5_15 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_21 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (5) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (4) := by omega
      rcases hc with hc | hc | hc | hc
      · exact e10_5_3 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_13 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_16 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_18 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_5_2 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_5 s hs h5 m hmdef k hk1 hk2 hc
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e10_5_1 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (5) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (4) := by omega
      rcases hc with hc | hc | hc | hc
      · exact e10_5_3 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_13 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_16 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_18 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_0 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_7 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_11 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) + (3) := by omega
      rcases hc with hc | hc
      · exact e10_5_8 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_17 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_4 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_12 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_20 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_5_2 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_5 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e10_5_15 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_21 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_6 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_10 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_22 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc
      · exact e10_5_9 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_14 s hs h5 m hmdef k hk1 hk2 hc
  · have hk9 : k % 9 = 0 ∨ k % 9 = 1 ∨ k % 9 = 2 ∨ k % 9 = 3 ∨ k % 9 = 4 ∨ k % 9 = 5 ∨ k % 9 = 6 ∨ k % 9 = 7 ∨ k % 9 = 8 := by omega
    rcases hk9 with hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9 | hk9
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc
      · exact e10_5_1 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (-2) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_6 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_10 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_22 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 2) := by omega
      rcases hc with hc | hc
      · exact e10_5_2 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_5 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (-1) * (k:ℤ) = (-3) * (m:ℤ) + (3) := by omega
      rcases hc with hc | hc
      · exact e10_5_8 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_17 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 1) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (5) ∨
        (-1) * (k:ℤ) = (-1) * (m:ℤ) + (4) := by omega
      rcases hc with hc | hc | hc | hc
      · exact e10_5_3 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_13 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_16 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_18 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 1) := by omega
      rcases hc with hc | hc
      · exact e10_5_9 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_14 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((0) * (m:ℤ) + (0) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (1) * (k:ℤ) = (3) * (m:ℤ) := by omega
      rcases hc with hc | hc
      · exact e10_5_15 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_21 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (-1) * (k:ℤ)) / 3) % 3 = 2) ∨
        (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((4) * (m:ℤ) + (2) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (1) * (k:ℤ) = (1) * (m:ℤ) + (-1) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_4 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_12 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_20 s hs h5 m hmdef k hk1 hk2 hc
    · have hc : (1) * (k:ℤ) = (2) * (m:ℤ) + (1) ∨
        (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((2) * (m:ℤ) + (1) - (1) * (k:ℤ)) / 3) % 3 = 0) ∨
        (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) % 3 = 0 ∧ 1 ≤ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) ≤ (m:ℤ) - 2 ∧ (((-2) * (m:ℤ) + (-1) - (-1) * (k:ℤ)) / 3) % 3 = 0) := by omega
      rcases hc with hc | hc | hc
      · exact e10_5_0 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_7 s hs h5 m hmdef k hk1 hk2 hc
      · exact e10_5_11 s hs h5 m hmdef k hk1 hk2 hc

end A_LuAdm

namespace A_LuAdm

lemma h3s (s : ℕ) : (3 : ZMod (3 * s)) * (s : ZMod (3 * s)) = 0 := by
  have h3 : ((3 * s : ℕ) : ZMod (3 * s)) = 0 := ZMod.natCast_self _
  push_cast at h3; exact h3

lemma rho3 (s : ℕ) (q : Quad (ZMod (3 * s))) : rho s (rho s (rho s q)) = q := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [rho, Prod.mk.injEq, true_and]
  linear_combination h3s s

lemma sigma_sigma (s : ℕ) (q : Quad (ZMod (3 * s))) : sigma s (sigma s q) = q := by
  obtain ⟨a, b, c, d⟩ := q
  simp [sigma]

lemma sigma_rho (s : ℕ) (q : Quad (ZMod (3 * s))) :
    sigma s (rho s q) = rho s (rho s (sigma s q)) := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [rho, sigma, Prod.mk.injEq, true_and]
  linear_combination (-1 : ZMod (3 * s)) * h3s s

lemma sigma_C (s : ℕ) : sigma s (Cquad s) = Cquad s := by
  unfold Cquad; split_ifs <;>
  · simp only [sigma, mkQ, Prod.mk.injEq]; push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

lemma C_mem_P (s : ℕ) : Cquad s ∈ Pset s := by
  unfold Cquad Pset; split_ifs <;> simp

def Sset (s : ℕ) : Finset (Quad (ZMod (3 * s))) := Pset s ∪ (Pset s).image (sigma s)

lemma mem_L (s : ℕ) (q : Quad (ZMod (3 * s))) : q ∈ Lset s ↔
    q ∈ Sset s ∨ (∃ p ∈ Sset s, rho s p = q) ∨ (∃ p ∈ Sset s, rho s (rho s p) = q) := by
  unfold Lset closeRS Sset
  simp only [Finset.mem_union, Finset.mem_image, or_assoc]

lemma S_L {s : ℕ} {p : Quad (ZMod (3 * s))} (h : p ∈ Sset s) :
    p ∈ Lset s ∧ rho s p ∈ Lset s ∧ rho s (rho s p) ∈ Lset s :=
  ⟨(mem_L s _).2 (Or.inl h), (mem_L s _).2 (Or.inr (Or.inl ⟨p, h, rfl⟩)),
    (mem_L s _).2 (Or.inr (Or.inr ⟨p, h, rfl⟩))⟩

lemma P_S {s : ℕ} {p : Quad (ZMod (3 * s))} (h : p ∈ Pset s) : p ∈ Sset s := by
  unfold Sset; exact Finset.mem_union_left _ h

lemma sigma_S {s : ℕ} {p : Quad (ZMod (3 * s))} (h : p ∈ Sset s) : sigma s p ∈ Sset s := by
  unfold Sset at *
  simp only [Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with h | ⟨p', hp', rfl⟩
  · exact Or.inr ⟨p, h, rfl⟩
  · rw [sigma_sigma]; exact Or.inl hp'

lemma rho_L {s : ℕ} {q : Quad (ZMod (3 * s))} (h : q ∈ Lset s) : rho s q ∈ Lset s := by
  rcases (mem_L s q).1 h with h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (S_L h).2.1
  · exact (S_L hp).2.2
  · rw [rho3]; exact (S_L hp).1

lemma sigma_L {s : ℕ} {q : Quad (ZMod (3 * s))} (h : q ∈ Lset s) : sigma s q ∈ Lset s := by
  rcases (mem_L s q).1 h with h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (S_L (sigma_S h)).1
  · rw [sigma_rho]; exact (S_L (sigma_S hp)).2.2
  · rw [sigma_rho, sigma_rho, rho3]; exact (S_L (sigma_S hp)).2.1

lemma H_L {s : ℕ} {q : Quad (ZMod (3 * s))} (h : q ∈ Hset s) : q ∈ Lset s := by
  rcases (mem_H s q).1 h with rfl | ⟨h1, _⟩ | ⟨q', h1, _, rfl⟩ | ⟨q', h1, _, rfl⟩
  · exact (S_L (P_S (C_mem_P s))).2.1
  · exact (S_L (P_S h1)).1
  · exact (S_L (P_S h1)).2.1
  · exact (S_L (P_S h1)).2.2

lemma card_P (s : ℕ) (hs : 5 ≤ s) (hodd : s % 2 = 1) : (Pset s).card ≤ (s - 1) / 2 + 1 := by
  unfold Pset
  split_ifs
  · refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add Finset.card_image_le Finset.card_le_two).trans ?_
    simp only [Nat.card_Icc]; omega
  · refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add Finset.card_image_le Finset.card_le_three).trans ?_
    simp only [Nat.card_Icc]; omega

lemma card_S (s : ℕ) (hs : 5 ≤ s) (hodd : s % 2 = 1) : (Sset s).card ≤ s := by
  have hsub : Sset s ⊆ Pset s ∪ ((Pset s).erase (Cquad s)).image (sigma s) := by
    intro q hq
    unfold Sset at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hq ⊢
    rcases hq with h | ⟨p, hp, rfl⟩
    · exact Or.inl h
    · by_cases hpc : p = Cquad s
      · subst hpc; rw [sigma_C]; exact Or.inl (C_mem_P s)
      · exact Or.inr ⟨p, ⟨hpc, hp⟩, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Pset s) (((Pset s).erase (Cquad s)).image (sigma s))
  have h3 := Finset.card_image_le (s := (Pset s).erase (Cquad s)) (f := sigma s)
  have h4 := Finset.card_erase_of_mem (C_mem_P s)
  have h5 := card_P s hs hodd
  have h6 : 0 < (Pset s).card := Finset.card_pos.2 ⟨_, C_mem_P s⟩
  omega

lemma card_L (s : ℕ) (hs : 5 ≤ s) (hodd : s % 2 = 1) : (Lset s).card ≤ 3 * s := by
  have h := card_S s hs hodd
  unfold Lset closeRS
  have e1 := Finset.card_union_le (Pset s ∪ (Pset s).image (sigma s) ∪
    (Pset s ∪ (Pset s).image (sigma s)).image (rho s))
    ((Pset s ∪ (Pset s).image (sigma s)).image (fun q => rho s (rho s q)))
  have e2 := Finset.card_union_le (Pset s ∪ (Pset s).image (sigma s))
    ((Pset s ∪ (Pset s).image (sigma s)).image (rho s))
  have e3 := Finset.card_image_le (s := Pset s ∪ (Pset s).image (sigma s)) (f := rho s)
  have e4 := Finset.card_image_le (s := Pset s ∪ (Pset s).image (sigma s))
    (f := fun q => rho s (rho s q))
  unfold Sset at h
  simp only at e1 e2 e3 e4 ⊢
  omega

/-- Surjectivity of a base form. -/
lemma surj_base (s : ℕ) (hs : 5 ≤ s) (hodd : s % 2 = 1) (e : Fin 11)
    (hneg : ∀ q, form e (sigma s q) = -form e q) (hC : form e (Cquad s) = 0)
    (hcov : ∀ k : ℕ, 1 ≤ k → 2 * k < 3 * s →
      ∃ h ∈ Hset s, form e h = (k : ZMod (3 * s)) ∨ form e h = -(k : ZMod (3 * s))) :
    ∀ y, ∃ q ∈ Lset s, form e q = y := by
  intro y
  by_cases hy : y = 0
  · exact ⟨Cquad s, (S_L (P_S (C_mem_P s))).1, by rw [hC, hy]⟩
  obtain ⟨k, hk1, hk2, hk⟩ := ne_zero_good hodd y hy
  obtain ⟨h, hH, hh⟩ := hcov k hk1 hk2
  have hL := H_L hH
  rcases hk with rfl | rfl <;> rcases hh with hh | hh
  · exact ⟨h, hL, hh⟩
  · exact ⟨sigma s h, sigma_L hL, by rw [hneg, hh, neg_neg]⟩
  · exact ⟨sigma s h, sigma_L hL, by rw [hneg, hh]⟩
  · exact ⟨h, hL, hh⟩

lemma surj_rot (s : ℕ) (e e' : Fin 11) (d : ZMod (3 * s))
    (hrot : ∀ q, form e (rho s q) = form e' q + d)
    (he : ∀ y, ∃ q ∈ Lset s, form e q = y) : ∀ y, ∃ q ∈ Lset s, form e' q = y := by
  intro y
  obtain ⟨p, hp, hpy⟩ := he (y + d)
  refine ⟨rho s (rho s p), rho_L (rho_L hp), ?_⟩
  have := hrot (rho s (rho s p))
  rw [rho3, hpy] at this
  exact (add_right_cancel this).symm

lemma form0 {G : Type*} [AddCommGroup G] (q : Quad G) : form 0 q = q.1 := rfl
lemma form1 {G : Type*} [AddCommGroup G] (q : Quad G) : form 1 q = q.2.1 := rfl
lemma form2 {G : Type*} [AddCommGroup G] (q : Quad G) : form 2 q = q.2.2.1 := rfl
lemma form4 {G : Type*} [AddCommGroup G] (q : Quad G) : form 4 q = q.2.2.2 + q.1 + q.2.1 - q.2.2.1 := rfl
lemma form5 {G : Type*} [AddCommGroup G] (q : Quad G) : form 5 q = q.2.2.2 + q.1 - q.2.1 + q.2.2.1 := rfl
lemma form8 {G : Type*} [AddCommGroup G] (q : Quad G) : form 8 q = q.2.2.2 - q.1 + q.2.1 - q.2.2.1 := rfl
lemma form9 {G : Type*} [AddCommGroup G] (q : Quad G) : form 9 q = q.2.2.2 - q.1 - q.2.1 + q.2.2.1 := rfl

lemma all_surj (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) (e : Fin 11) :
    ∀ y, ∃ q ∈ Lset s, form e q = y := by
  have h6 := odd_of_cop hcop
  have hodd : s % 2 = 1 := by omega
  have C0 : (Cquad s).1 = 0 := C_fst s
  have Cz : (Cquad s).2.2.2 = 0 := by unfold Cquad; split_ifs <;> simp [mkQ]
  have Cyz : (Cquad s).2.2.1 = -(Cquad s).2.1 := by
    unfold Cquad; split_ifs <;> · simp only [mkQ]; push_cast; ring
  have s0 : ∀ y, ∃ q ∈ Lset s, form 0 q = y :=
    surj_base s hs hodd 0 (fun q => rfl) C0 (fun k hk1 hk2 => by
      obtain ⟨q, hq, h⟩ := H_cover s hs h6 k hk1 hk2; exact ⟨q, hq, h⟩)
  have s3 : ∀ y, ∃ q ∈ Lset s, form 3 q = y :=
    surj_base s hs hodd 3 (fun q => by rw [form3, form3]; simp only [sigma]; abel)
      (by rw [form3, C0, Cz, Cyz]; abel) (fun k hk1 hk2 => by
        rcases h6 with h | h
        · exact cov3_1 s hs h k hk1 hk2
        · exact cov3_5 s hs h k hk1 hk2)
  have s10 : ∀ y, ∃ q ∈ Lset s, form 10 q = y :=
    surj_base s hs hodd 10 (fun q => by rw [form10, form10]; simp only [sigma]; abel)
      (by rw [form10, C0, Cz, Cyz]; abel) (fun k hk1 hk2 => by
        rcases h6 with h | h
        · exact cov10_1 s hs h k hk1 hk2
        · exact cov10_5 s hs h k hk1 hk2)
  have s7 : ∀ y, ∃ q ∈ Lset s, form 7 q = y :=
    surj_base s hs hodd 7 (fun q => by rw [form7, form7]; simp only [sigma]; abel)
      (by rw [form7, C0, Cz, Cyz]; abel) (fun k hk1 hk2 => by
        rcases h6 with h | h
        · exact cov7_1 s hs h k hk1 hk2
        · exact cov7_5 s hs h k hk1 hk2)
  have s6 : ∀ y, ∃ q ∈ Lset s, form 6 q = y :=
    surj_base s hs hodd 6 (fun q => by rw [form6, form6]; simp only [sigma]; abel)
      (by rw [form6, C0, Cz, Cyz]; abel) (fun k hk1 hk2 => by
        rcases h6 with h | h
        · exact cov6_1 s hs h k hk1 hk2
        · exact cov6_5 s hs h k hk1 hk2)
  have s1 := surj_rot s 0 1 0 (fun q => by rw [form0, form1]; simp [rho]) s0
  have s2 := surj_rot s 1 2 0 (fun q => by rw [form1, form2]; simp [rho]) s1
  have s5 := surj_rot s 7 5 (s : ZMod (3 * s))
    (fun q => by rw [form7, form5]; simp only [rho]; abel) s7
  have s4 := surj_rot s 5 4 (s : ZMod (3 * s))
    (fun q => by rw [form5, form4]; simp only [rho]; abel) s5
  have s8 := surj_rot s 6 8 (s : ZMod (3 * s))
    (fun q => by rw [form6, form8]; simp only [rho]; abel) s6
  have s9 := surj_rot s 8 9 (s : ZMod (3 * s))
    (fun q => by rw [form8, form9]; simp only [rho]; abel) s8
  fin_cases e
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10

end A_LuAdm

theorem A_LuAdm.adm (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) :
    Lu2026OA.IsAdmissible (Lu2026OA.Lset s) := by
  have h6 := A_LuAdm.odd_of_cop hcop
  have hodd : s % 2 = 1 := by omega
  have : NeZero (3 * s) := ⟨by omega⟩
  intro e y
  have hsurj := A_LuAdm.all_surj s hs hcop e
  obtain ⟨q, hq, hqy⟩ := hsurj y
  refine ⟨q, ⟨hq, hqy⟩, ?_⟩
  rintro q' ⟨hq', hq'y⟩
  have himg : (Lu2026OA.Lset s).image (Lu2026OA.form e) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨p, hp, hpx⟩ := hsurj x
    exact Finset.mem_image.2 ⟨p, hp, hpx⟩
  have hcard : ((Lu2026OA.Lset s).image (Lu2026OA.form e)).card = (Lu2026OA.Lset s).card := by
    apply le_antisymm (Finset.card_image_le)
    rw [himg, Finset.card_univ, ZMod.card]
    exact A_LuAdm.card_L s hs hodd
  have hinj := Finset.card_image_iff.1 hcard
  exact hinj hq' hq (hq'y.trans hqy.symm)

theorem solution (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) :
    Lu2026OA.HasDMAdder (ZMod (3 * s)) := by
  have h6 := A_LuAdm.odd_of_cop hcop
  have hodd : s % 2 = 1 := by omega
  have adm := A_LuAdm.adm s hs hcop
  choose qOf hq using fun y : ZMod (3 * s) => (adm 0 y).exists
  have injF : ∀ e : Fin 11, Function.Injective (fun y => form e (qOf y)) := by
    intro e y1 y2 h
    have h1 := (adm e (form e (qOf y1))).unique ⟨(hq y1).1, rfl⟩ ⟨(hq y2).1, h.symm⟩
    rw [← (hq y1).2, ← (hq y2).2, h1]
  have two : (2 : ZMod (3 * s)) * (((3 * s + 1) / 2 : ℕ) : ZMod (3 * s)) = 1 := by
    have e : 2 * ((3 * s + 1) / 2) = 3 * s + 1 := by omega
    have := congrArg (fun n : ℕ => (n : ZMod (3 * s))) e
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
    rw [this]
    have h3 : ((3 * s : ℕ) : ZMod (3 * s)) = 0 := ZMod.natCast_self _
    push_cast at h3; rw [h3, zero_add]
  have inj_dbl : Function.Injective (fun x : ZMod (3 * s) => x + x) := by
    intro a b h
    have : (2 : ZMod (3 * s)) * a = 2 * b := by rw [two_mul, two_mul]; exact h
    have := congrArg (HMul.hMul ((((3 * s + 1) / 2 : ℕ) : ZMod (3 * s)))) this
    rwa [← mul_assoc, ← mul_assoc, mul_comm _ (2 : ZMod (3 * s)), two, one_mul, one_mul] at this
  have : NeZero (3 * s) := ⟨by omega⟩
  have bij : ∀ (e : Fin 11) (g : ZMod (3 * s) → ZMod (3 * s)), Function.Injective g →
      ∀ {F : ZMod (3 * s) → ZMod (3 * s)}, (∀ y, F y = g (form e (qOf y))) →
      Function.Bijective F := by
    intro e g hg F hF
    have : F = g ∘ (fun y => form e (qOf y)) := funext hF
    rw [this]
    exact Finite.injective_iff_bijective.1 (hg.comp (injF e))
  refine ⟨fun i y => colOf (qOf y) i, fun y => adderOf (qOf y), ?_, ?_, ?_⟩
  · intro h l hne
    fin_cases h <;> fin_cases l
    · exact absurd rfl hne
    · exact bij 0 (fun x => x + x) inj_dbl (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 10 (fun x => -x) neg_injective (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 8 (fun x => -x) neg_injective (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 0 (fun x => -(x + x)) (neg_injective.comp inj_dbl) (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact absurd rfl hne
    · exact bij 6 (fun x => -x) neg_injective (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 4 (fun x => -x) neg_injective (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 10 (fun x => x) Function.injective_id (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 6 (fun x => x) Function.injective_id (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact absurd rfl hne
    · exact bij 1 (fun x => -(x + x)) (neg_injective.comp inj_dbl) (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 8 (fun x => x) Function.injective_id (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 4 (fun x => x) Function.injective_id (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 1 (fun x => x + x) inj_dbl (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact absurd rfl hne
  · exact bij 2 (fun x => x + x) inj_dbl (fun y => by simp [adderOf, form])
  · intro h l hne
    fin_cases h <;> fin_cases l
    · exact absurd rfl hne
    · exact bij 0 (fun x => x + x) inj_dbl (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 9 (fun x => -x) neg_injective (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 7 (fun x => -x) neg_injective (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 0 (fun x => -(x + x)) (neg_injective.comp inj_dbl) (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact absurd rfl hne
    · exact bij 5 (fun x => -x) neg_injective (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 3 (fun x => -x) neg_injective (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 9 (fun x => x) Function.injective_id (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 5 (fun x => x) Function.injective_id (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact absurd rfl hne
    · exact bij 1 (fun x => -(x + x)) (neg_injective.comp inj_dbl) (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 7 (fun x => x) Function.injective_id (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 3 (fun x => x) Function.injective_id (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact bij 1 (fun x => x + x) inj_dbl (fun y => by simp [colOf, adderOf, withAdder, form] <;> ring)
    · exact absurd rfl hne
