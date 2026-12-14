-- Prove2me | solution 1 for ReadTwiceCount.marginal_le_half
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:57.898461+00:00
-- url     : https://prove2.me/submissions/265f5ab9-52ed-4afa-8812-6853ce58ffe8

import Mathlib
import Definitions.hex_37.hex_09.Def_ReadTwiceCount_pFalse

open ReadTwiceCount

private theorem dangling_occurrence {M : ℕ} {H : Formula M} {h : Lit M}
    (hd : IsDangling H h) {C : List (Lit M)} (hc : C ∈ H.clauses)
    {l : Lit M} (hl : l ∈ C) (hv : l.1 = h.1) : l = h := by
  let L := H.clauses.flatten.filter fun x => decide (x.1 = h.1)
  have len : L.length = H.occ h.1 := by
    unfold Formula.occ
    rw [← List.countP_flatten, List.countP_eq_length_filter]
  have ml : l ∈ L :=
    List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨C, hc, hl⟩, decide_eq_true hv⟩
  have pos := List.length_pos_of_mem ml
  have one : H.occ h.1 = 1 := Nat.le_antisymm hd.1 (len ▸ pos)
  have mh : h ∈ L :=
    List.mem_filter.mpr ⟨List.mem_flatten.mpr (hd.2 one), decide_eq_true rfl⟩
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (len.trans one)
  rw [hx, List.mem_singleton] at ml mh
  exact ml.trans mh.symm

private theorem falseCount_le_flip {M : ℕ} (H : Formula M) (h : Lit M)
    (hd : IsDangling H h) : falseCount H h ≤ falseCount H (h.1, !h.2) := by
  let flip := fun (σ : Fin M → Bool) (v : Fin M) => if v = h.1 then !σ v else σ v
  have inv : Function.Involutive flip := by
    intro σ
    funext v
    by_cases e : v = h.1 <;> simp [flip, e]
  unfold falseCount
  refine Finset.card_le_card_of_injOn flip ?_ inv.injective.injOn
  intro σ hσ
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    Formula.eval, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hσ ⊢
  have ht : flip σ h.1 = h.2 := by
    simpa only [flip, if_pos rfl] using Bool.not_eq_iff.mpr hσ.2
  refine ⟨?_, by simp [ht]⟩
  intro C hc
  obtain ⟨l, hl, he⟩ := hσ.1 C hc
  refine ⟨l, hl, ?_⟩
  by_cases hv : l.1 = h.1
  · rw [dangling_occurrence hd hc hl hv]
    exact ht
  · simpa only [flip, if_neg hv] using he

theorem solution {M : ℕ} (H : Formula M) (h : Lit M) (hRT : ReadTwice H)
    (hN : Normalized H) (hD : IsDangling H h) (hZ : 0 < Z H) :
    0 ≤ pFalse H h ∧ pFalse H h ≤ 1 / 2 ∧ (H.occ h.1 = 0 → pFalse H h = 1 / 2) := by
  have total : falseCount H (h.1, !h.2) + falseCount H h = Z H := by
    simpa only [falseCount, Z, Finset.filter_filter, ne_eq, Bool.eq_not_iff, not_not] using
      (Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun σ : Fin M → Bool => H.eval σ = true)
        (fun σ => σ h.1 = h.2))
  have le := falseCount_le_flip H h hD
  have zpos : 0 < (Z H : ℚ) := by exact_mod_cast hZ
  unfold pFalse
  refine ⟨by positivity, (div_le_div_iff₀ zpos (by norm_num)).mpr ?_, ?_⟩
  · rw [one_mul]
    exact_mod_cast (show falseCount H h * 2 ≤ Z H by omega)
  · intro free
    have hd' : IsDangling H (h.1, !h.2) :=
      ⟨hD.1, fun one => by change H.occ h.1 = 1 at one; omega⟩
    have rev : falseCount H (h.1, !h.2) ≤ falseCount H h := by
      simpa only [Bool.not_not, Prod.mk.eta] using falseCount_le_flip H (h.1, !h.2) hd'
    apply (div_eq_div_iff zpos.ne' (by norm_num)).mpr
    rw [one_mul]
    exact_mod_cast (show falseCount H h * 2 = Z H by omega)
