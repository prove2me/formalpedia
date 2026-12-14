-- Prove2me | solution 1 for MultiwaySoS.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:52.488481+00:00
-- url     : https://prove2.me/submissions/2969eadd-d08d-4b5d-9013-5a89e37ce8bc

import Mathlib
import Definitions.hex_7f.hex_32.Def_MultiwaySoS_Algorithm

open MultiwaySoS

private lemma sub_map_sums {α : Type} (l : List α) (f g : α → ℤ) :
    (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    abel

private lemma budget_cons {n : ℕ} (i a : Fin n) (l : List (Fin n))
    (h : (a :: l).Nodup) (C : ℤ) :
    (if i ∈ a :: l then C else 0) =
      (if a = i then C else 0) + (if i ∈ l then C else 0) := by
  by_cases ha : a = i
  · subst a
    simp [(List.nodup_cons.mp h).1]
  · simp [ha, Ne.symm ha]

-- Each of the two lists can charge the budget for i only once.
private lemma zip_sum_bound {n : ℕ} (i : Fin n) (C : ℤ) (f : Fin n × Fin n → ℤ)
    (l r : List (Fin n)) (hl : l.Nodup) (hr : r.Nodup) (hlen : l.length = r.length)
    (hf : ∀ a ∈ l, ∀ b ∈ r, |f (a, b)| ≤
      (if a = i then C else 0) + (if b = i then C else 0)) :
    |((l.zip r).map f).sum| ≤ (if i ∈ l then C else 0) + (if i ∈ r then C else 0) := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have hhead := hf a (by simp) b (by simp)
      have htail := ih r (List.nodup_cons.mp hl).2 (List.nodup_cons.mp hr).2
        (by simpa using hlen)
        (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [budget_cons i a l hl, budget_cons i b r hr]
      exact (abs_add_le _ _).trans ((add_le_add hhead htail).trans_eq (by ac_rfl))

theorem solution {n d : ℕ} (I : Instance n d) (σ : Fin d → List (Fin n))
    (hσ : IsCyclicOrder I σ) (m : Fin d) (i : Fin n) (hi : i ∈ I.conf m) (q q' : Fin n → ℤ)
    (N : ℕ) (hN : ∀ j ∈ I.conf m, |q j - q' j| ≤ N) :
    |deltaPhi I (σ m) m q' i - deltaPhi I (σ m) m q i| ≤ 8 * N := by
  obtain ⟨hnd, hmem⟩ := hσ m
  have him := (hmem i).mpr hi
  simp only [deltaPhi, phiM, sub_map_sums]
  refine (zip_sum_bound i (4 * N) _ _ _ hnd (List.nodup_rotate.mpr hnd)
    (List.length_rotate _ _).symm ?_).trans ?_
  · intro a ha b hb
    have ha' := (hmem a).mp ha
    have hb' := (hmem b).mp (List.mem_rotate.mp hb)
    -- A virtual match subtracts the same unit from both endpoints.
    have hdiff (v : Fin n → ℤ) :
        nextVirtual I m v i a - nextVirtual I m v i b =
          v a - v b + ((if a = i then 1 else 0) - (if b = i then 1 else 0)) := by
      unfold nextVirtual
      split <;> simp only [Instance.Mz, if_pos ha', if_pos hb'] <;> ring
    have expand (x y t : ℤ) :
        ((x + t)^2 - x^2) - ((y + t)^2 - y^2) = 2 * (x - y) * t := by ring
    rw [hdiff, hdiff, expand]
    have haN := abs_le.mp (hN a ha')
    have hbN := abs_le.mp (hN b hb')
    rw [abs_le]
    split_ifs <;> norm_num <;> omega
  · simp only [List.mem_rotate, if_pos him]
    omega
