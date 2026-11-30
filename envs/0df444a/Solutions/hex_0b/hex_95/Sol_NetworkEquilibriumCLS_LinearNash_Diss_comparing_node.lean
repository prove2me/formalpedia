-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.comparing_node
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:51:27.477117+00:00
-- url     : https://prove2.me/submissions/c83b340f-087f-426e-b79a-5ee98528ac2f

import Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated

open Finset NetworkEquilibriumCLS.LinearNash

theorem solution {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut w b) (v : Fin n)
    (L : List (Fin n × Fin n)) (p q : Fin n) (c : Bool)
    (hnd : (p :: q :: (L.map Prod.fst ++ L.map Prod.snd)).Nodup)
    (hpair : ∀ e ∈ L, NetworkEquilibriumCLS.LinearNash.symW w v e.1 = NetworkEquilibriumCLS.LinearNash.symW w v e.2 ∧ b e.1 ≠ b e.2)
    (hp : b p = c) (hq : b q = c)
    (hrest : ∑ r ∈ (p :: q :: (L.map Prod.fst ++ L.map Prod.snd)).toFinsetᶜ, NetworkEquilibriumCLS.LinearNash.symW w v r <
      NetworkEquilibriumCLS.LinearNash.symW w v p + NetworkEquilibriumCLS.LinearNash.symW w v q) :
    b v = !c := by
  set K := (p :: q :: (L.map Prod.fst ++ L.map Prod.snd)) with hK
  set W := fun r => symW w v r with hW
  -- sums over the filtered toFinset, as list sums
  have hsum : ∀ P : Fin n → Bool,
      ∑ r ∈ K.toFinset.filter (fun r => b r = P r), W r =
        (if b p = P p then W p else 0) + (if b q = P q then W q else 0) +
        (L.map (fun e => (if b e.1 = P e.1 then W e.1 else 0) + (if b e.2 = P e.2 then W e.2 else 0))).sum := by
    intro P
    rw [Finset.sum_filter, List.sum_toFinset _ hnd]
    simp only [hK, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map]
    rw [List.sum_map_add]
    simp only [Function.comp_def]
    ring
  have hpairsum : ∀ d : Bool,
      (L.map (fun e => (if b e.1 = d then W e.1 else 0) + (if b e.2 = d then W e.2 else 0))).sum =
        (L.map (fun e => W e.1)).sum := by
    intro d
    congr 1
    apply List.map_congr_left
    intro e he
    obtain ⟨h1, h2⟩ := hpair e he
    simp only [hW]
    rw [← h1]
    cases hb1 : b e.1 <;> cases hb2 : b e.2 <;> cases d <;> simp_all
  apply localMaxCut_dominated w b hb v K.toFinset (!c)
  have e1 := hsum (fun _ => !c)
  have e2 := hsum (fun _ => !!c)
  rw [e1, e2, hpairsum, hpairsum]
  rw [hp, hq]
  have hc1 : ¬ (c = !c) := by cases c <;> decide
  rw [if_neg hc1, if_neg hc1, Bool.not_not, if_pos rfl, if_pos rfl]
  have hWp : W p = symW w v p := rfl
  have hWq : W q = symW w v q := rfl
  rw [hWp, hWq]
  have hr : ∑ r ∈ K.toFinsetᶜ, symW w v r < symW w v p + symW w v q := hrest
  omega
