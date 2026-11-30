-- Prove2me | solution 1 for LefebvreVariations.kissing_number_eight_lower
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:49:16.653662+00:00
-- url     : https://prove2.me/submissions/5a9f0110-6036-499c-a686-3f8b7a1f96af

import Definitions.hex_77.hex_0a.Def_KissingNumber


namespace E8Kissing

/-- Integer dot product of two coordinate lists. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: v, b :: w => a * b + dot v w
  | _, _ => 0

/-- The 112 vectors `±2e_i ± 2e_j`, `i < j`. -/
def typeA : List (List ℤ) :=
  (List.range 8).flatMap fun i => (List.range 8).flatMap fun j =>
    if i < j then
      [2, -2].flatMap fun s => [2, -2].map fun t =>
        (List.range 8).map fun k => if k = i then s else if k = j then t else 0
    else []

/-- All `±1` sign vectors of length `n`. -/
def signs : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (signs n).flatMap fun v => [1 :: v, -1 :: v]

/-- The 128 vectors `(±1)^8` with an even number of `-1`. -/
def typeB : List (List ℤ) :=
  (signs 8).filter fun v => (v.count (-1)) % 2 == 0

def roots : List (List ℤ) := typeA ++ typeB

def pairOK : List (List ℤ) → Bool
  | [] => true
  | v :: rest => rest.all (fun w => decide (dot v w ≤ 4)) && pairOK rest

theorem roots_length : roots.length = 240 := by decide +kernel

theorem roots_norm : roots.all (fun v => v.length == 8 && dot v v == 8) = true := by
  decide +kernel

theorem roots_pair : pairOK roots = true := by decide +kernel

theorem pairwise_of_pairOK : ∀ l : List (List ℤ), pairOK l = true →
    l.Pairwise (fun v w => dot v w ≤ 4)
  | [], _ => List.Pairwise.nil
  | v :: rest, h => by
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (pairwise_of_pairOK rest h.2)

theorem dot_comm : ∀ v w : List ℤ, dot v w = dot w v
  | a :: v, b :: w => by simp [dot, dot_comm v w, mul_comm]
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

open KissingNumber

/-- Scaled embedding `v ↦ v / √8`. -/
noncomputable def toE (v : List ℤ) : Ambient 8 :=
  WithLp.toLp 2 (fun i : Fin 8 => (v.getD i 0 : ℝ) / Real.sqrt 8)

theorem inner_toE (v w : List ℤ) (hv : v.length = 8) (hw : w.length = 8) :
    inner ℝ (toE v) (toE w) = (dot v w : ℝ) / 8 := by
  match v, w, hv, hw with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7], _, _ =>
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h0 : Real.sqrt 8 ≠ 0 := by positivity
    simp [toE, PiLp.inner_apply, Fin.sum_univ_eight, dot]
    field_simp
    rw [h8]
    ring

end E8Kissing

open KissingNumber E8Kissing in
theorem solution : (240 : ℕ∞) ≤ kissingNumber 8 := by
  have hlen : ∀ v ∈ roots, v.length = 8 ∧ dot v v = 8 := by
    intro v hv
    have := List.all_eq_true.mp roots_norm v hv
    simpa using this
  have hpw := pairwise_of_pairOK roots roots_pair
  have hself : ∀ v ∈ roots, inner ℝ (toE v) (toE v) = 1 := by
    intro v hv
    rw [inner_toE v v (hlen v hv).1 (hlen v hv).1, (hlen v hv).2]
    norm_num
  have : Std.Symm (fun v w : List ℤ => dot v w ≤ 4) := ⟨fun a b h => by rwa [dot_comm]⟩
  have hpair : ∀ v ∈ roots, ∀ w ∈ roots, v ≠ w → inner ℝ (toE v) (toE w) ≤ 1 / 2 := by
    intro v hv w hw hne
    have hd : dot v w ≤ 4 := hpw.forall hv hw hne
    rw [inner_toE v w (hlen v hv).1 (hlen w hw).1]
    have : (dot v w : ℝ) ≤ 4 := by exact_mod_cast hd
    linarith
  have hnd : (roots.map toE).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw.imp_of_mem fun {v w} hv hw hd heq => ?_
    have h1 : inner ℝ (toE v) (toE w) = 1 := by rw [← heq]; exact hself v hv
    rw [inner_toE v w (hlen v hv).1 (hlen w hw).1] at h1
    have : (dot v w : ℝ) ≤ 4 := by exact_mod_cast hd
    linarith
  let C : KissingConfig 8 :=
    { points := (roots.map toE).toFinset
      unit_norm := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        rw [norm_eq_sqrt_real_inner, hself v hv, Real.sqrt_one]
      inner_le := by
        intro x hx y hy hxy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hpair v hv w hw (fun h => hxy (h ▸ rfl)) }
  have hcard : C.points.card = 240 := by
    show (roots.map toE).toFinset.card = 240
    rw [List.toFinset_card_of_nodup hnd, List.length_map, roots_length]
  have := le_iSup (fun C : KissingConfig 8 => (C.points.card : ℕ∞)) C
  rw [hcard] at this
  exact_mod_cast this
