-- Prove2me | solution 1 for LinTimeQEC.proposition_6_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:50:07.947576+00:00
-- url     : https://prove2.me/submissions/6fa3534d-242c-46a3-a302-232845d97b35

import Mathlib
import Definitions.hex_30.hex_97.Def_LinTimeQEC_Structured

open LinTimeQEC

lemma ltq_card_aux (β : ℕ) {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : Fin β × α => P x.2).card = β * (Finset.univ.filter P).card := by
  rw [← Finset.univ_product_univ, Finset.filter_product_right, Finset.card_product]
  simp

theorem solution {V M : Type} [Fintype V] [Fintype M] [DecidableEq V] [DecidableEq M]
    (β : ℕ) (adj : V → M → Bool) (k D : ℕ) (hG : IsStructured adj k D) :
    IsStructured (duplicate β adj) k (β * D) := by
  obtain ⟨hdegV, hdegM, part, hpart, nbr, hinj, hnbr, s, hs, hQ⟩ := hG
  set e : Fin β × Fin D ≃ Fin (β * D) := finProdFinEquiv
  refine ⟨fun v => by convert hdegV v.2 using 2; rfl, fun u => ?_, part,
    fun v a => by convert hpart v.2 a using 2; rfl,
    fun u x => ((e.symm x).1, nbr u (e.symm x).2), fun u x y hxy => ?_, fun u v => ?_,
    s, hs, fun a b hab => ?_⟩
  · rw [← hdegM u, ← ltq_card_aux β (fun v => adj v u = true)]
    convert rfl using 2; rfl
  · simp only [Prod.mk.injEq] at hxy
    exact e.symm.injective (Prod.ext hxy.1 (hinj u hxy.2))
  · simp only [duplicate]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (hnbr u v.2).1 h
      exact ⟨e (v.1, i), by simp [hi]⟩
    · rintro ⟨x, rfl⟩
      exact (hnbr u _).2 ⟨_, rfl⟩
  · obtain ⟨r, Qp, hsz, hw⟩ := hQ a b hab
    refine ⟨r, fun x => Qp (e.symm x).2, fun i => ?_, fun u hu => ?_⟩
    · have hc : (Finset.univ.filter fun x : Fin (β * D) => Qp (e.symm x).2 = i).card =
          β * (Finset.univ.filter fun x => Qp x = i).card := by
        rw [← ltq_card_aux β (fun x => Qp x = i)]
        apply Finset.card_equiv e.symm
        intro x; simp
      rw [hc]
      obtain ⟨h1, h2⟩ := hsz i
      push_cast
      constructor
      · calc ((β : ℝ) * D) / (2 * s) = β * (D / (2 * s)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      · calc (β : ℝ) * _ ≤ β * (2 * D / s) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * (β * D) / s := by ring
    · obtain ⟨w, hwi, hwp, hwN, hwo⟩ := hw u hu
      refine ⟨w, hwi, hwp, fun i v => ?_, fun u' hu' hr v => ?_⟩
      · simp only [duplicate]
        rw [hwN i v.2]
        constructor
        · rintro ⟨x, hx, hv⟩
          exact ⟨e (v.1, x), by simp [hx], by simp [hv]⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, hx, rfl⟩
      · simpa [duplicate] using hwo u' hu' hr v.2
