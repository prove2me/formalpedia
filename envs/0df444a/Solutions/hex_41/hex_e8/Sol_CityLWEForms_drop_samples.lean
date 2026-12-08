-- Prove2me | solution 1 for CityLWEForms.drop_samples
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:24.857755+00:00
-- url     : https://prove2.me/submissions/14be8990-74fe-4463-aa7f-17ccef59005e

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

namespace CityLWEForms

open Matrix

theorem prob_eq {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_nonneg' {Ω : Type} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

theorem prob_congr_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  simp only [prob_eq]
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by intro a ha; simpa [← h] using ha)
    (by intro a _ b _ hab; exact e.injective hab)
    (by intro b hb; exact ⟨e.symm b, by simpa [h] using hb, by simp⟩)

theorem prob_fst {Ω R : Type} [Fintype Ω] [Fintype R] [Nonempty R] (E : Ω → Prop) :
    prob (fun x : Ω × R => E x.1) = prob E := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : Ω × R => E x.1)) = (Finset.univ.filter E) ×ˢ Finset.univ := by
    ext x; simp
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  rw [mul_div_mul_right _ _ hR]

theorem prob_pull {Ω Ω' R : Type} [Fintype Ω] [Fintype Ω'] [Fintype R] [Nonempty R]
    (e : Ω ≃ Ω' × R) (F : Ω → Prop) (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω).1) :
    prob F = prob E :=
  (prob_congr_equiv e F _ h).trans (prob_fst E)

theorem prob_and_indep {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    prob (fun x : X × Y => P x.1 ∧ Q x.2) = prob P * prob Q := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : X × Y => P x.1 ∧ Q x.2)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext x; simp
  rw [h, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

theorem prob_le_add {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, F ω → G ω ∨ Bad ω) : prob F ≤ prob G + prob Bad := by
  classical
  simp only [prob_eq]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) ∪ (Finset.univ.filter Bad) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

theorem prob_mono {Ω : Type} [Fintype Ω] (F G : Ω → Prop) (h : ∀ ω, F ω → G ω) :
    prob F ≤ prob G := by
  classical
  simp only [prob_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  exact_mod_cast Finset.card_le_card this

theorem prob_abs_sub_le {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (F ω ↔ G ω)) : |prob F - prob G| ≤ prob Bad := by
  have h1 := prob_le_add F G Bad (fun ω hF => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).1 hF))
  have h2 := prob_le_add G F Bad (fun ω hG => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).2 hG))
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem prob_snd_le {C Ω : Type} [Fintype C] [Fintype Ω] (E : Ω → Prop) :
    prob (fun x : C × Ω => E x.2) ≤ prob E := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · have : prob (fun x : C × Ω => E x.2) = 0 := by
      simp only [prob_eq]; simp
    rw [this]; exact prob_nonneg' E
  · exact le_of_eq (prob_pull (Equiv.prodComm C Ω) _ E (fun ω => Iff.rfl))

theorem prob_exists_le_sum {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  classical
  simp only [prob_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter (fun ω => ∃ i, E i ω)) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card this).trans Finset.card_biUnion_le
  exact_mod_cast h2

/-- Splitting `Fin (m + m')`-indexed tuples. -/
def splitEquiv (α : Type) (m m' : ℕ) : (Fin (m + m') → α) ≃ (Fin m → α) × (Fin m' → α) :=
  (Fin.appendEquiv m m').symm

theorem splitEquiv_fst {α : Type} {m m' : ℕ} (f : Fin (m + m') → α) (i : Fin m) :
    (splitEquiv α m m' f).1 i = f (Fin.castAdd m' i) := rfl

theorem splitEquiv_snd {α : Type} {m m' : ℕ} (f : Fin (m + m') → α) (i : Fin m') :
    (splitEquiv α m m' f).2 i = f (Fin.natAdd m i) := rfl

theorem drop_samples_aux {q n m : ℕ} [NeZero q] {C : Type} [Fintype C] (m' : ℕ)
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (D : C → Inst q n m → Bool) :
    advLWE σ χ (dropRed m' D) = advLWE σ χ D := by
  unfold advLWE adv
  congr 2
  · let e : C × (Matrix (Fin (m + m')) (Fin n) (ZMod q) × σ.Ω × (Fin (m + m') → χ.Ω)) ≃
        (C × (Matrix (Fin m) (Fin n) (ZMod q) × σ.Ω × (Fin m → χ.Ω))) ×
          (Matrix (Fin m') (Fin n) (ZMod q) × (Fin m' → χ.Ω)) :=
      { toFun := fun x => ((x.1, ((splitEquiv (Fin n → ZMod q) m m' x.2.1).1, x.2.2.1,
            (splitEquiv χ.Ω m m' x.2.2.2).1)),
          ((splitEquiv (Fin n → ZMod q) m m' x.2.1).2, (splitEquiv χ.Ω m m' x.2.2.2).2))
        invFun := fun y => (y.1.1, ((splitEquiv (Fin n → ZMod q) m m').symm (y.1.2.1, y.2.1),
          y.1.2.2.1, (splitEquiv χ.Ω m m').symm (y.1.2.2.2, y.2.2)))
        left_inv := by
          intro x
          have h := (splitEquiv (Fin n → ZMod q) m m').symm_apply_apply x.2.1
          simp only [Equiv.symm_apply_apply, Prod.mk.eta]
          exact Prod.ext rfl (Prod.ext h rfl)
        right_inv := by intro y; simp }
    apply prob_pull e
    intro x
    exact Iff.rfl
  · let e : C × Inst q n (m + m') ≃ (C × Inst q n m) × Inst q n m' :=
      { toFun := fun x => ((x.1, ((splitEquiv (Fin n → ZMod q) m m' x.2.1).1,
            (splitEquiv (ZMod q) m m' x.2.2).1)),
          ((splitEquiv (Fin n → ZMod q) m m' x.2.1).2, (splitEquiv (ZMod q) m m' x.2.2).2))
        invFun := fun y => (y.1.1, ((splitEquiv (Fin n → ZMod q) m m').symm (y.1.2.1, y.2.1),
          (splitEquiv (ZMod q) m m').symm (y.1.2.2, y.2.2)))
        left_inv := by
          intro x
          have h := (splitEquiv (Fin n → ZMod q) m m').symm_apply_apply x.2.1
          simp only [Equiv.symm_apply_apply, Prod.mk.eta]
          exact Prod.ext rfl (Prod.ext h rfl)
        right_inv := by intro y; simp }
    apply prob_pull e
    intro x
    exact Iff.rfl

end CityLWEForms

open CityLWEForms Matrix in
theorem solution {q n m : ℕ} [NeZero q] {C : Type} [Fintype C] (m' : ℕ)
    (σ : CityLWEForms.Dist (Fin n → ZMod q)) (χ : CityLWEForms.Dist (ZMod q)) (D : C → Inst q n m → Bool) :
    advLWE σ χ (dropRed m' D) = advLWE σ χ D :=
  CityLWEForms.drop_samples_aux m' σ χ D
