-- Prove2me | Definitions.hex_ec.hex_bf.Def_CB_97
-- name    : CB_97
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:36:17.488309+00:00
-- url     : https://prove2.me/theorems/ecbfa525-44ec-499e-9f03-eb735d9f1159
-- title:
--   Coordinating Boundaries library, part 97
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.DAG.Arcs` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_94`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_d9.hex_3e.Def_Complexitylib_0ebd467_Foundations_Data_List_EraseDupsBy
import Definitions.hex_69.hex_9a.Def_CB_94

section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1
theorem mr_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a + A * b < A * B :=
  calc a + A * b < A + A * b := by omega
    _ = A * (b + 1) := by ring
    _ ≤ A * B := Nat.mul_le_mul_left _ hb
theorem mr_div {a A b : ℕ} (ha : a < A) : (a + A * b) / A = b := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
theorem mr_mod {a A b : ℕ} (ha : a < A) : (a + A * b) % A = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
section
variable (x : DIn)
theorem P2_pos : 0 < P2 x := by unfold P2; positivity
theorem Md_pos : 0 < Md x := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
def Val (r i u t : ℕ) : Prop := r < (rsx x).length ∧ i < Md x ∧ u < P2 x ∧ t ≤ Hh x
theorem idx_eq (r i u t : ℕ) :
    idx x r i u t = 1 + (t + (Hh x + 1) * (u + P2 x * (i + Md x * r))) := by
  unfold idx; ring
theorem code_lt {r i u t : ℕ} (h : Val x r i u t) :
    t + (Hh x + 1) * (u + P2 x * (i + Md x * r)) < nS x := by
  obtain ⟨hr, hi, hu, ht⟩ := h
  have h1 : i + Md x * r < Md x * (rsx x).length := mr_lt hi hr
  have h2 : u + P2 x * (i + Md x * r) < P2 x * (Md x * (rsx x).length) := mr_lt hu h1
  have h3 := mr_lt (show t < Hh x + 1 by omega) h2
  unfold nS
  calc _ < _ := h3
    _ = _ := by ring
theorem idx_le {r i u t : ℕ} (h : Val x r i u t) : idx x r i u t ≤ nS x := by
  rw [idx_eq]; have := code_lt x h; omega
theorem idx_pos (r i u t : ℕ) : 1 ≤ idx x r i u t := by rw [idx_eq]; omega
theorem dec_idx {r i u t : ℕ} (h : Val x r i u t) :
    dR x (idx x r i u t - 1) = r ∧ dI x (idx x r i u t - 1) = i ∧ dU x (idx x r i u t - 1) = u ∧
      dT x (idx x r i u t - 1) = t := by
  obtain ⟨hr, hi, hu, ht⟩ := h
  have e : idx x r i u t - 1 = t + (Hh x + 1) * (u + P2 x * (i + Md x * r)) := by
    rw [idx_eq]; omega
  have ht' : t < Hh x + 1 := by omega
  unfold dR dI dU dT
  rw [e, mr_div ht', mr_mod ht', mr_div hu, mr_mod hu, mr_div hi, mr_mod hi]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem val_dec {v : ℕ} (hv : v < nS x) : Val x (dR x v) (dI x v) (dU x v) (dT x v) := by
  have hH : 0 < Hh x + 1 := by omega
  have hP := P2_pos x
  have hM := Md_pos x
  refine ⟨?_, Nat.mod_lt _ hM, Nat.mod_lt _ hP, by unfold dT; have := Nat.mod_lt v hH; omega⟩
  unfold dR
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
  unfold nS at hv
  calc v < _ := hv
    _ = _ := by ring
theorem idx_dec {v : ℕ} (hv : v < nS x) : idx x (dR x v) (dI x v) (dU x v) (dT x v) = v + 1 := by
  have hH : 0 < Hh x + 1 := by omega
  rw [idx_eq]
  unfold dR dI dU dT
  have e1 := Nat.mod_add_div v (Hh x + 1)
  have e2 := Nat.mod_add_div (v / (Hh x + 1)) (P2 x)
  have e3 := Nat.mod_add_div (v / (Hh x + 1) / P2 x) (Md x)
  rw [e3, e2]; omega
theorem mem_raw {a : Arc} : a ∈ raw x ↔ a = (nS x + 1, nS x + 2, none) ∨ a ∈ rootArcs x ∨
    ∃ v < min (nS x) (fu x), a ∈ arcsFrom x v := by
  unfold raw; simp [List.mem_flatMap]
theorem mem_dg {a : Arc} : a ∈ dg x ↔ a ∈ raw x := by
  unfold dg; exact List.mem_eraseDupsBy_eq
theorem dg_nodup : (dg x).Nodup := List.nodup_eraseDupsBy_eq _
theorem mem_rootArcs {a : Arc} : a ∈ rootArcs x ↔ ∃ r < (rsx x).length, injB x r = true ∧
    a = (0, idx x r 0 0 (Lo x), none) := by
  unfold rootArcs
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨r, ⟨hr, hi⟩, rfl⟩; exact ⟨r, hr, hi, rfl⟩
  · rintro ⟨r, hr, hi, rfl⟩; exact ⟨r, ⟨hr, hi⟩, rfl⟩
theorem mem_arcsAt {v r i u t : ℕ} {a : Arc} : a ∈ arcsAt x v r i u t ↔
    (∃ j < (Lx x).2.length, cond x r i u t j = true ∧ a = jArc x v r i u t j) ∨
    (i + 1 < Md x ∧ a = (v + 1, idx x r (i + 1) u (Lo x), none)) ∨
    (accB x r u = true ∧ a = (v + 1, nS x + 2, none)) := by
  unfold arcsAt nextA accA
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro (⟨j, ⟨hj, hc⟩, rfl⟩ | h | h)
    · exact Or.inl ⟨j, hj, hc, rfl⟩
    · split_ifs at h with h1; · exact Or.inr (Or.inl ⟨h1, by simpa using h⟩)
      · simp at h
    · split_ifs at h with h1; · exact Or.inr (Or.inr ⟨h1, by simpa using h⟩)
      · simp at h
  · rintro (⟨j, hj, hc, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact Or.inl ⟨j, ⟨hj, hc⟩, rfl⟩
    · exact Or.inr (Or.inl (by simp [h1]))
    · exact Or.inr (Or.inr (by simp [h1]))
theorem tail_arcsAt {v r i u t : ℕ} {a : Arc} (h : a ∈ arcsAt x v r i u t) : a.1 = v + 1 := by
  rcases (mem_arcsAt x).1 h with ⟨j, -, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
theorem tail_raw {a : Arc} (h : a ∈ raw x) : a.1 ≤ nS x + 1 := by
  rcases (mem_raw x).1 h with rfl | h | ⟨v, hv, h⟩
  · simp
  · obtain ⟨r, -, -, rfl⟩ := (mem_rootArcs x).1 h; simp
  · rw [tail_arcsAt x h]; have := min_le_left (nS x) (fu x); omega
theorem arc_ok (hLH : Lo x ≤ Hh x) {a : Arc} (h : a ∈ raw x) :
    a.1 < a.2.1 ∧ a.2.1 ≤ nS x + 2 ∧ ∀ j, a.2.2 = some j → j < (Lx x).2.length := by
  rcases (mem_raw x).1 h with rfl | h | ⟨v, hv, h⟩
  · simp
  · obtain ⟨r, hr, -, rfl⟩ := (mem_rootArcs x).1 h
    have hval : Val x r 0 0 (Lo x) := ⟨hr, Md_pos x, P2_pos x, hLH⟩
    refine ⟨idx_pos x _ _ _ _, show idx x r 0 0 (Lo x) ≤ nS x + 2 by have := idx_le x hval; omega,
      by simp⟩
  · have hv' : v < nS x := lt_of_lt_of_le hv (min_le_left _ _)
    have hval := val_dec x hv'
    have hid := idx_dec x hv'
    unfold arcsFrom at h
    set r := dR x v; set i := dI x v; set u := dU x v; set t := dT x v
    rcases (mem_arcsAt x).1 h with ⟨j, hj, hc, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · unfold cond at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
        decide_eq_false_iff_not] at hc
      obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hcK⟩, hbit⟩, -⟩, hfin⟩ := hc
      have hmin : min (col x r j) (fu x) = col x r j :=
        min_eq_left (le_of_lt (lt_of_lt_of_le hcK (min_le_right _ _)))
      have hbit' : u.testBit (col x r j) = false := by unfold tb at hbit; rwa [hmin] at hbit
      have hu' : u + 2 ^ col x r j < P2 x :=
        add_two_pow_lt hval.2.2.1 hbit' hcK
      have ht' : stj x t j + (job (Lx x) j).1 ≤ Hh x := le_trans hfin (min_le_right _ _)
      have hval' : Val x r i (u + 2 ^ col x r j) (stj x t j + (job (Lx x) j).1) :=
        ⟨hval.1, hval.2.1, hu', ht'⟩
      unfold jArc
      rw [hmin]
      refine ⟨?_, by have := idx_le x hval'; simp only; omega, by simp [hj]⟩
      simp only
      rw [← hid, idx_eq, idx_eq]
      have hW : u + P2 x * (i + Md x * r) + 1 ≤ u + 2 ^ col x r j + P2 x * (i + Md x * r) := by
        have := Nat.one_le_two_pow (n := col x r j); omega
      have := Nat.mul_le_mul_left (Hh x + 1) hW
      have ht := hval.2.2.2
      nlinarith
    · have hval' : Val x r (i + 1) u (Lo x) := ⟨hval.1, h1, hval.2.2.1, hLH⟩
      refine ⟨?_, by have := idx_le x hval'; simp only; omega, by simp⟩
      simp only
      rw [← hid, idx_eq, idx_eq]
      have hP := P2_pos x
      have hW : (Hh x + 1) * (u + P2 x * (i + Md x * r)) + (Hh x + 1) ≤
          (Hh x + 1) * (u + P2 x * (i + 1 + Md x * r)) := by
        have : u + P2 x * (i + Md x * r) + 1 ≤ u + P2 x * (i + 1 + Md x * r) := by
          have e : P2 x * (i + 1 + Md x * r) = P2 x * (i + Md x * r) + P2 x := by ring
          omega
        have := Nat.mul_le_mul_left (Hh x + 1) this
        rw [mul_add, mul_one] at this; exact this
      have ht := hval.2.2.2
      omega
    · refine ⟨by simp only; omega, by simp, by simp⟩
end
end CoordBoundaries.Throughput.M2.DAG
end


