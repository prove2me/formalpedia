-- Prove2me | solution 1 for CityEtM.etm_cpa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T19:36:03.57016+00:00
-- url     : https://prove2.me/submissions/c26bd9d4-50bc-44cd-be31-425517a545fd

import Mathlib
import Definitions.hex_67.hex_7a.Def_CityEtM

namespace CityEtM

open Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (fun w => by simp)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w => by simpa using h w)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun w => E w ∨ F w) ≤ prob E + prob F := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

/-- identical until bad. -/
lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop) (h : ∀ w, E w → F w ∨ B w) :
    prob E - prob F ≤ prob B := by
  have := (prob_mono _ _ h).trans (prob_or_le F B)
  linarith

lemma abs_prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop)
    (h1 : ∀ w, E w → F w ∨ B w) (h2 : ∀ w, F w → E w ∨ B w) :
    |prob E - prob F| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le F E B h2; linarith
  · exact prob_sub_le E F B h1

/-- averaging over a uniform bit. -/
lemma prob_bool {X : Type*} [Fintype X] (E : Bool → X → Prop) :
    prob (fun w : Bool × X => E w.1 w.2) = (prob (E false) + prob (E true)) / 2 := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card]
  have hc : (univ.filter (fun w : Bool × X => E w.1 w.2)).card =
      (univ.filter (E false)).card + (univ.filter (E true)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
      Fintype.sum_bool]
    ring
  rw [hc, Fintype.card_prod, Fintype.card_bool]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
  · simp [h]
  · field_simp

/-- union bound over a guessed index, through an equivalence. -/
lemma prob_guess {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (q : ℕ)
    (e : Ω₁ × Fin q ≃ Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop)
    (h : ∀ w, E w → ∃ j, F (e (w, j))) : prob E ≤ q * prob F := by
  classical
  rw [← prob_equiv e F]
  rw [prob_eq_card, prob_eq_card, Fintype.card_prod, Fintype.card_fin]
  set G := univ.filter (fun p : Ω₁ × Fin q => F (e p))
  have hle : (univ.filter E).card ≤ G.card := by
    calc (univ.filter E).card ≤ (G.image Prod.fst).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          obtain ⟨j, hj⟩ := h w hw
          exact Finset.mem_image.2 ⟨(w, j), by simp [G, hj], rfl⟩
      _ ≤ G.card := Finset.card_image_le
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have : (univ.filter E) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hw; obtain ⟨j, _⟩ := h w hw; exact j.elim0
    simp [this]
  · rcases Nat.eq_zero_or_pos (Fintype.card Ω₁) with h0 | h0
    · simp [h0]
    · have hq' : (0:ℝ) < q := by exact_mod_cast hq
      have h0' : (0:ℝ) < Fintype.card Ω₁ := by exact_mod_cast h0
      rw [show (q:ℝ) * ((G.card : ℝ) / ((Fintype.card Ω₁ : ℕ) * (q : ℕ) : ℕ)) =
          (G.card : ℝ) / (Fintype.card Ω₁ : ℝ) by push_cast; field_simp]
      apply div_le_div_of_nonneg_right _ h0'.le
      exact_mod_cast hle

end CityEtM

namespace CityEtM

variable (Sc : SE) (Mac : MAC Sc.C) (qE : ℕ)

lemma run_tagLR (ke : Sc.K) (kt : Mac.Kt) (r : Fin qE → Sc.ρ) (b : Bool) :
    ∀ (c : OComp ((EtM Sc Mac).M × (EtM Sc Mac).M) (Option (EtM Sc Mac).C) Bool) (i : ℕ),
      c.run (cpaO (EtM Sc Mac) qE (ke, kt) r b) i =
        (tagLR Sc Mac kt c).run (cpaO Sc qE ke r b) i
  | .ret a, i => rfl
  | .query mm k, i => by
    simp only [tagLR, OComp.run]
    by_cases h : i < qE
    · have e1 : cpaO (EtM Sc Mac) qE (ke, kt) r b i mm =
          (some (Sc.enc ke (if b then mm.2 else mm.1) (r ⟨i, h⟩),
            Mac.tag kt (Sc.enc ke (if b then mm.2 else mm.1) (r ⟨i, h⟩))), i + 1) := by
        simp [cpaO, h, EtM]
      have e2 : cpaO Sc qE ke r b i mm =
          (some (Sc.enc ke (if b then mm.2 else mm.1) (r ⟨i, h⟩)), i + 1) := by
        simp [cpaO, h]
      rw [e1, e2]
      exact run_tagLR ke kt r b _ _
    · have e1 : cpaO (EtM Sc Mac) qE (ke, kt) r b i mm = (none, i) := by simp [cpaO, h]
      have e2 : cpaO Sc qE ke r b i mm = (none, i) := by simp [cpaO, h]
      rw [e1, e2]
      exact run_tagLR ke kt r b _ _

theorem etm_cpa' (A : OAdv ((EtM Sc Mac).M × (EtM Sc Mac).M) (Option (EtM Sc Mac).C) Bool) :
    advCPA (EtM Sc Mac) qE A = advCPA Sc qE (cpaRed Sc Mac A) := by
  let e : A.Ω × (Sc.K × Mac.Kt) × (Fin qE → Sc.ρ) ≃ (A.Ω × Mac.Kt) × Sc.K × (Fin qE → Sc.ρ) :=
    { toFun := fun w => ((w.1, w.2.1.2), w.2.1.1, w.2.2)
      invFun := fun w => (w.1.1, (w.2.1, w.1.2), w.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have key : ∀ b, prob (fun w => cpaOut (EtM Sc Mac) qE A b w = true) =
      prob (fun w => cpaOut Sc qE (cpaRed Sc Mac A) b w = true) := by
    intro b
    refine Eq.trans ?_ (prob_equiv e (fun w => cpaOut Sc qE (cpaRed Sc Mac A) b w = true))
    unfold prob
    congr 4
    funext w
    obtain ⟨ω, ⟨ke, kt⟩, r⟩ := w
    exact congrArg (fun x => x.1 = true) (run_tagLR Sc Mac qE ke kt r b (A.comp ω) 0)
  unfold advCPA
  rw [key, key]

end CityEtM

open CityEtM in
theorem solution (Sc : SE) (Mac : MAC Sc.C) (qE : ℕ)
    (A : OAdv ((EtM Sc Mac).M × (EtM Sc Mac).M) (Option (EtM Sc Mac).C) Bool) :
    advCPA (EtM Sc Mac) qE A = advCPA Sc qE (cpaRed Sc Mac A) :=
  CityEtM.etm_cpa' Sc Mac qE A
