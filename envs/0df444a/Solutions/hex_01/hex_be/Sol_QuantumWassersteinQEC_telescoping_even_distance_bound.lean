-- Prove2me | solution 1 for QuantumWassersteinQEC.telescoping_even_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:48:32.656605+00:00
-- url     : https://prove2.me/submissions/49f71a47-fbaf-4b0d-9d6e-54efc98875bd

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (t : Nat) (ht : 1 ≤ t) (q a : Nat → Int)
    (h_qa : ∀ r, r < t → q r ≤ a r)
    (h_aq : ∀ r, r + 1 < t → a r ≤ q (r + 1))
    (hq0 : 0 ≤ q 0) :
    let sumQ := (List.range t).foldl (fun acc r => acc + q r) 0;
    let sumA := (List.range (t - 1)).foldl (fun acc r => acc + a r) 0;
    -a (t - 1) ≤ 2 * (sumQ - sumA) - a (t - 1) ∧
    2 * (sumQ - sumA) - a (t - 1) ≤ a (t - 1) := by
  have h_upper : ∀ k, k ≤ t - 1 →
      (List.range k).foldl (fun acc r => acc + q r) 0 ≤
      (List.range k).foldl (fun acc r => acc + a r) 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ t - 1 := Nat.le_of_succ_le hk
      have hlt : k < t := by omega
      have h1 := ih hk'
      have h2 := h_qa k hlt
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      omega
  have h_lower : ∀ k, k ≤ t - 1 →
      (List.range k).foldl (fun acc r => acc + a r) 0 -
      (List.range k).foldl (fun acc r => acc + q r) 0 ≤ q k - q 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ t - 1 := Nat.le_of_succ_le hk
      have hlt : k + 1 < t := by omega
      have h1 := ih hk'
      have h2 := h_aq k hlt
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      omega
  have h_split : (List.range t).foldl (fun acc r => acc + q r) 0 =
      (List.range (t - 1)).foldl (fun acc r => acc + q r) 0 + q (t - 1) := by
    cases t with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hu := h_upper (t - 1) (Nat.le_refl (t - 1))
  have hl := h_lower (t - 1) (Nat.le_refl (t - 1))
  have hlast := h_qa (t - 1) (by omega)
  dsimp only
  rw [h_split]
  omega
