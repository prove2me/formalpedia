-- Prove2me | solution 1 for CityOAEP.spdow_pdow
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:47.730511+00:00
-- url     : https://prove2.me/submissions/049a26a8-98a1-4472-ad86-bf0ea57c190d

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP

theorem prob_eq_sum' {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ a, if E a then (1:ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  classical
  unfold prob
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

theorem sol_spdow_pdow {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [Inhabited S]
    (F : TDP (S × T)) (L : ℕ) (I : Inv F.PK (S × T) (List S)) :
    advSPDOW F L I ≤ L * advPDOW F (pickRed L I) := by
  classical
  unfold advSPDOW advPDOW
  rw [prob_eq_sum', prob_eq_sum']
  set l : I.Ω → F.KC → S × T → List S := fun ω kc x =>
    (I.run ω (F.keygen kc).1 (F.eval (F.keygen kc).1 x)).take L with hl
  have hB : (∑ w : I.Ω × F.KC × (S × T), if w.2.2.1 ∈ (I.run w.1 (F.keygen w.2.1).1
      (F.eval (F.keygen w.2.1).1 w.2.2)).take L then (1:ℝ) else 0) =
      ∑ ω, ∑ kc, ∑ x, if x.1 ∈ l ω kc x then (1:ℝ) else 0 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Fintype.sum_prod_type]
  have hA : (∑ w : (pickRed L I).Ω × F.KC × (S × T),
      if (pickRed L I).run w.1 (F.keygen w.2.1).1 (F.eval (F.keygen w.2.1).1 w.2.2) = w.2.2.1
      then (1:ℝ) else 0) =
      ∑ ω, ∑ kc, ∑ x, ∑ i : Fin L, if (l ω kc x)[i.val]?.getD default = x.1
        then (1:ℝ) else 0 := by
    show (∑ w : (I.Ω × Fin L) × F.KC × (S × T), _) = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kc _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun (s : S) _ => Finset.sum_comm
  have hpt : ∀ ω kc x, (if x.1 ∈ l ω kc x then (1:ℝ) else 0) ≤
      ∑ i : Fin L, if (l ω kc x)[i.val]?.getD default = x.1 then (1:ℝ) else 0 := by
    intro ω kc x
    split_ifs with h
    · obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem h
      have hjL : j < L := by
        have := List.length_take_le L (I.run ω (F.keygen kc).1 (F.eval (F.keygen kc).1 x))
        simp only [hl] at hj; omega
      have : (if (l ω kc x)[(⟨j, hjL⟩ : Fin L).val]?.getD default = x.1 then (1:ℝ) else 0) = 1 := by
        simp [List.getElem?_eq_getElem hj, hjx]
      refine le_trans (le_of_eq this.symm) ?_
      exact Finset.single_le_sum (f := fun i : Fin L =>
        if (l ω kc x)[i.val]?.getD default = x.1 then (1:ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ _)
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hle : (∑ ω, ∑ kc, ∑ x, if x.1 ∈ l ω kc x then (1:ℝ) else 0) ≤
      ∑ ω, ∑ kc, ∑ x, ∑ i : Fin L, if (l ω kc x)[i.val]?.getD default = x.1
        then (1:ℝ) else 0 :=
    Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun kc _ => Finset.sum_le_sum fun x _ =>
      hpt ω kc x
  rw [hB, hA]
  show _ ≤ (L:ℝ) * (_ / (Fintype.card ((I.Ω × Fin L) × F.KC × (S × T)) : ℝ))
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    have : ∀ ω kc x, (if x.1 ∈ l ω kc x then (1:ℝ) else 0) = 0 := by
      intro ω kc x; simp [hl]
    simp [this]
  · have hLr : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [mul_div_assoc', show (Fintype.card I.Ω : ℝ) * (L:ℝ) * ((Fintype.card F.KC : ℝ) *
        ((Fintype.card S : ℝ) * (Fintype.card T : ℝ))) = L * ((Fintype.card I.Ω : ℝ) *
        ((Fintype.card F.KC : ℝ) * ((Fintype.card S : ℝ) * (Fintype.card T : ℝ)))) by ring,
      mul_div_mul_left _ _ hLr]
    exact div_le_div_of_nonneg_right hle (by positivity)

end CityOAEP

open CityOAEP in
theorem solution {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [Inhabited S]
    (F : TDP (S × T)) (L : ℕ) (I : Inv F.PK (S × T) (List S)) :
    advSPDOW F L I ≤ L * advPDOW F (pickRed L I) := by
  exact CityOAEP.sol_spdow_pdow F L I
