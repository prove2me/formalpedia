-- Prove2me | solution 1 for CityEtM.etm_cca
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T19:36:06.188309+00:00
-- url     : https://prove2.me/submissions/da3b4429-4e25-48d5-9321-321ee65d95c4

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

namespace CityEtM

variable (Sc : SE) (qE qD : ℕ)

/-- the hybrid oracle: decryption always answers `none`; the flag records a fresh valid
decryption query. -/
def hO (k : Sc.K) (r : Fin qE → Sc.ρ) (b : Bool) :
    ℕ × List Sc.C × ℕ × Bool → (Sc.M × Sc.M) ⊕ Sc.C →
      (Option Sc.C ⊕ Option Sc.M) × (ℕ × List Sc.C × ℕ × Bool)
  | (i, L, v, w), .inl mm =>
    if h : i < qE then
      (.inl (some (Sc.enc k (if b then mm.2 else mm.1) (r ⟨i, h⟩))),
        (i + 1, L ++ [Sc.enc k (if b then mm.2 else mm.1) (r ⟨i, h⟩)], v, w))
    else (.inl none, (i, L, v, w))
  | (i, L, v, w), .inr c =>
    if v < qD then
      (.inr none, (i, L, v + 1, w || ((Sc.dec k c).isSome && decide (c ∉ L))))
    else (.inr none, (i, L, v, w))

variable (k : Sc.K) (r : Fin qE → Sc.ρ) (b : Bool)

lemma run_noDec : ∀ (c : OComp ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool)
    (i : ℕ) (L : List Sc.C) (v : ℕ) (w : Bool),
    (c.run (hO Sc qE qD k r b) (i, L, v, w)).1 = ((noDec Sc c).run (cpaO Sc qE k r b) i).1
  | .ret a, i, L, v, w => rfl
  | .query (.inl mm) f, i, L, v, w => by
    simp only [noDec, OComp.run]
    by_cases h : i < qE
    · simp only [hO, cpaO, h, dif_pos]
      exact run_noDec _ _ _ _ _
    · simp only [hO, cpaO, h, dif_neg, not_false_eq_true]
      exact run_noDec _ _ _ _ _
  | .query (.inr c) f, i, L, v, w => by
    simp only [noDec, OComp.run]
    by_cases h : v < qD
    · simp only [hO, h, if_pos]
      exact run_noDec _ _ _ _ _
    · simp only [hO, h, if_neg, not_false_eq_true]
      exact run_noDec _ _ _ _ _

lemma run_fwd : ∀ (c : OComp ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool)
    (s : ℕ × List Sc.C × ℕ × Bool),
    (c.run (hO Sc qE qD k r b) s).2 = ((fwdDec Sc b c).run (intO Sc qE qD k r) s).2
  | .ret a, s => rfl
  | .query (.inl mm) f, ⟨i, L, v, w⟩ => by
    simp only [fwdDec, OComp.run]
    by_cases h : i < qE
    · simp only [hO, intO, h, dif_pos]
      exact run_fwd _ _
    · simp only [hO, intO, h, dif_neg, not_false_eq_true]
      exact run_fwd _ _
  | .query (.inr c) f, ⟨i, L, v, w⟩ => by
    simp only [fwdDec, OComp.run]
    by_cases h : v < qD
    · simp only [hO, intO, h, if_pos]
      exact run_fwd _ _
    · simp only [hO, intO, h, if_neg, not_false_eq_true]
      exact run_fwd _ _

lemma run_mono : ∀ (c : OComp ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool)
    (i : ℕ) (L : List Sc.C) (v : ℕ),
    (c.run (hO Sc qE qD k r b) (i, L, v, true)).2.2.2.2 = true
  | .ret a, i, L, v => rfl
  | .query (.inl mm) f, i, L, v => by
    simp only [OComp.run]
    by_cases h : i < qE
    · simp only [hO, h, dif_pos]
      exact run_mono _ _ _ _
    · simp only [hO, h, dif_neg, not_false_eq_true]
      exact run_mono _ _ _ _
  | .query (.inr c) f, i, L, v => by
    simp only [OComp.run]
    by_cases h : v < qD
    · simp only [hO, h, if_pos, Bool.true_or]
      exact run_mono _ _ _ _
    · simp only [hO, h, if_neg, not_false_eq_true]
      exact run_mono _ _ _ _

lemma run_agree : ∀ (c : OComp ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool)
    (i : ℕ) (L : List Sc.C) (v : ℕ),
    (c.run (hO Sc qE qD k r b) (i, L, v, false)).2.2.2.2 = false →
    (c.run (ccaO Sc qE qD k r b) (i, L, v)).1 = (c.run (hO Sc qE qD k r b) (i, L, v, false)).1
  | .ret a, i, L, v, _ => rfl
  | .query (.inl mm) f, i, L, v, hb => by
    simp only [OComp.run] at hb ⊢
    by_cases h : i < qE
    · simp only [hO, ccaO, h, dif_pos] at hb ⊢
      exact run_agree _ _ _ _ hb
    · simp only [hO, ccaO, h, dif_neg, not_false_eq_true] at hb ⊢
      exact run_agree _ _ _ _ hb
  | .query (.inr c) f, i, L, v, hb => by
    simp only [OComp.run] at hb ⊢
    by_cases h : v < qD
    · simp only [hO, ccaO, h, if_pos, Bool.false_or] at hb ⊢
      by_cases hf : ((Sc.dec k c).isSome && decide (c ∉ L)) = true
      · rw [hf, run_mono] at hb
        exact absurd hb (by decide)
      · have hf' : ((Sc.dec k c).isSome && decide (c ∉ L)) = false := by simpa using hf
        rw [hf'] at hb
        have hans : (if c ∈ L then none else Sc.dec k c) = none := by
          split_ifs with hc
          · rfl
          · simp only [Bool.and_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
              decide_eq_false_iff_not, not_not] at hf'
            rcases hf' with h1 | h1
            · exact h1
            · exact absurd h1 hc
        rw [hans, hf']
        exact run_agree _ _ _ _ hb
    · simp only [hO, ccaO, h, if_neg, not_false_eq_true] at hb ⊢
      exact run_agree _ _ _ _ hb

theorem ae_cca' (A : OAdv ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool) :
    advCCA Sc qE qD A ≤ advCPA Sc qE (cpaOfCca Sc A) + 2 * advINT Sc qE qD (intOfCca Sc A) := by
  -- events on Ω = A.Ω × K × R
  let E : Bool → A.Ω × Sc.K × (Fin qE → Sc.ρ) → Prop := fun b w => ccaOut Sc qE qD A b w = true
  let H : Bool → A.Ω × Sc.K × (Fin qE → Sc.ρ) → Bool × (ℕ × List Sc.C × ℕ × Bool) :=
    fun b w => (A.comp w.1).run (hO Sc qE qD w.2.1 w.2.2 b) (0, [], 0, false)
  let F : Bool → A.Ω × Sc.K × (Fin qE → Sc.ρ) → Prop := fun b w => (H b w).1 = true
  let B : Bool → A.Ω × Sc.K × (Fin qE → Sc.ρ) → Prop := fun b w => (H b w).2.2.2.2 = true
  have hF : ∀ b, prob (F b) = prob (fun w => cpaOut Sc qE (cpaOfCca Sc A) b w = true) := by
    intro b
    unfold prob
    congr 4
    funext w
    obtain ⟨ω, k, r⟩ := w
    exact congrArg (fun x => x = true) (run_noDec Sc qE qD k r b (A.comp ω) 0 [] 0 false)
  have hB : advINT Sc qE qD (intOfCca Sc A) = (prob (B false) + prob (B true)) / 2 := by
    let e : Bool × (A.Ω × Sc.K × (Fin qE → Sc.ρ)) ≃ (A.Ω × Bool) × Sc.K × (Fin qE → Sc.ρ) :=
      { toFun := fun p => ((p.2.1, p.1), p.2.2.1, p.2.2.2)
        invFun := fun p => (p.1.2, p.1.1, p.2.1, p.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← prob_bool B]
    unfold advINT
    refine Eq.trans (prob_equiv e (intWins Sc qE qD (intOfCca Sc A))).symm ?_
    unfold prob
    congr 4
    funext p
    obtain ⟨b, ω, k, r⟩ := p
    exact (congrArg (fun x => x.2.2.2 = true) (run_fwd Sc qE qD k r b (A.comp ω) (0, [], 0, false))).symm
  have hEF : ∀ b, |prob (E b) - prob (F b)| ≤ prob (B b) := by
    intro b
    have key : ∀ w, ¬ B b w → (E b w ↔ F b w) := by
      intro w hw
      have hw' : (H b w).2.2.2.2 = false := by simpa [B] using hw
      simp only [E, F, ccaOut]
      rw [run_agree Sc qE qD w.2.1 w.2.2 b (A.comp w.1) 0 [] 0 hw']
    apply abs_prob_sub_le
    · intro w hE
      by_cases hb : B b w
      · exact Or.inr hb
      · exact Or.inl ((key w hb).1 hE)
    · intro w hE
      by_cases hb : B b w
      · exact Or.inr hb
      · exact Or.inl ((key w hb).2 hE)
  unfold advCCA advCPA
  rw [hB, ← hF, ← hF]
  have h0 := hEF false
  have h1 := hEF true
  calc |prob (E false) - prob (E true)|
      ≤ |prob (E false) - prob (F false)| + |prob (F false) - prob (F true)| +
          |prob (F true) - prob (E true)| := by
        have := abs_sub_le (prob (E false)) (prob (F false)) (prob (E true))
        have := abs_sub_le (prob (F false)) (prob (F true)) (prob (E true))
        linarith
    _ ≤ _ := by
        rw [abs_sub_comm (prob (F true))]
        linarith

end CityEtM

namespace CityEtM

variable (Sc : SE) (Mac : MAC Sc.C) (qE qV : ℕ)
variable (ke : Sc.K) (kt : Mac.Kt) (r : Fin qE → Sc.ρ)

lemma etm_dec_isSome (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt c, Mac.vrfy kt c (Mac.tag kt c) = true) (m : Sc.M) (ρ0 : Sc.ρ) :
    ((EtM Sc Mac).dec (ke, kt) (Sc.enc ke m ρ0, Mac.tag kt (Sc.enc ke m ρ0))).isSome = true := by
  simp [EtM, hMAC, hSE]

lemma sim_int (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt c, Mac.vrfy kt c (Mac.tag kt c) = true) :
    ∀ (c : OComp ((EtM Sc Mac).M ⊕ (EtM Sc Mac).C) (Option (EtM Sc Mac).C ⊕ Bool) Unit)
      (i : ℕ) (L : List (Sc.C × Mac.T)) (v : ℕ),
      (∀ ct ∈ L, ((EtM Sc Mac).dec (ke, kt) ct).isSome = true) →
      (c.run (intO (EtM Sc Mac) qE qV (ke, kt) r) (i, L, v, false)).2.2.2.2 = true →
      ∃ j, v ≤ j ∧ j < qV ∧ ∃ ct,
        ((simInt Sc Mac qE qV ke r j c i L v).run (sufO Mac kt) L).1 = some ct ∧
        Mac.vrfy kt ct.1 ct.2 = true ∧
        ct ∉ ((simInt Sc Mac qE qV ke r j c i L v).run (sufO Mac kt) L).2
  | .ret a, i, L, v, _, hw => by simp [OComp.run] at hw
  | .query (.inl m) f, i, L, v, hL, hw => by
    simp only [OComp.run] at hw
    by_cases h : i < qE
    · simp only [intO, h, dif_pos] at hw
      have hL' : ∀ ct ∈ L ++ [(Sc.enc ke m (r ⟨i, h⟩), Mac.tag kt (Sc.enc ke m (r ⟨i, h⟩)))],
          ((EtM Sc Mac).dec (ke, kt) ct).isSome = true := by
        intro ct hct
        rcases List.mem_append.1 hct with hct | hct
        · exact hL ct hct
        · rw [List.mem_singleton.1 hct]; exact etm_dec_isSome Sc Mac ke kt hSE hMAC m _
      obtain ⟨j, hj1, hj2, ct, h1, h2, h3⟩ := sim_int hSE hMAC _ _ _ _ hL' hw
      refine ⟨j, hj1, hj2, ct, ?_⟩
      simp only [simInt, h, dif_pos, OComp.run, sufO]
      exact ⟨h1, h2, h3⟩
    · simp only [intO, h, dif_neg, not_false_eq_true] at hw
      obtain ⟨j, hj1, hj2, ct, h1, h2, h3⟩ := sim_int hSE hMAC _ _ _ _ hL hw
      refine ⟨j, hj1, hj2, ct, ?_⟩
      simp only [simInt, h, dif_neg, not_false_eq_true]
      exact ⟨h1, h2, h3⟩
  | .query (.inr ct) f, i, L, v, hL, hw => by
    simp only [OComp.run] at hw
    by_cases h : v < qV
    · simp only [intO, h, if_pos, Bool.false_or] at hw
      by_cases hf : ((EtM Sc Mac).dec (ke, kt) ct).isSome = true ∧ ct ∉ L
      · -- this query is the first fresh valid one: guess j = v
        refine ⟨v, le_rfl, h, ct, ?_⟩
        simp only [simInt, h, if_pos, OComp.run]
        refine ⟨trivial, ?_, hf.2⟩
        by_contra hv
        have := hf.1
        simp [hv] at this
      · replace hw : (OComp.run (intO (EtM Sc Mac) qE qV (ke, kt) r)
            (f (Sum.inr ((EtM Sc Mac).dec (ke, kt) ct).isSome)) (i, L, v + 1, false)).2.2.2.2 =
              true := by
          convert hw using 6
          congr 3
          symm
          rw [Bool.eq_false_iff]
          intro hx
          apply hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          exact hx
        obtain ⟨j, hj1, hj2, ct', h1, h2, h3⟩ := sim_int hSE hMAC _ _ _ _ hL hw
        have hjv : v ≠ j := by omega
        refine ⟨j, by omega, hj2, ct', ?_⟩
        simp only [simInt, h, if_pos, hjv, if_false]
        convert (⟨h1, h2, h3⟩ : _ ∧ _ ∧ _) using 6 <;>
        · by_cases hc : ct ∈ L
          · have := hL ct hc
            have this' : (if Mac.vrfy kt ct.1 ct.2 = true then Sc.dec ke ct.1 else none).isSome =
              true := this
            simp only [hc, decide_true, this']
          · have hn : ((EtM Sc Mac).dec (ke, kt) ct).isSome = false := by
              rw [Bool.eq_false_iff]; intro h1; exact hf ⟨h1, hc⟩
            have hn' : (if Mac.vrfy kt ct.1 ct.2 = true then Sc.dec ke ct.1 else none).isSome =
              false := hn
            simp only [hc, decide_false, hn']
    · simp only [intO, h, if_neg, not_false_eq_true] at hw
      obtain ⟨j, hj1, hj2, ct', h1, h2, h3⟩ := sim_int hSE hMAC _ _ _ _ hL hw
      refine ⟨j, hj1, hj2, ct', ?_⟩
      simp only [simInt, h, if_neg, not_false_eq_true]
      exact ⟨h1, h2, h3⟩

theorem etm_int' (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt c, Mac.vrfy kt c (Mac.tag kt c) = true)
    (A : OAdv ((EtM Sc Mac).M ⊕ (EtM Sc Mac).C) (Option (EtM Sc Mac).C ⊕ Bool) Unit) :
    advINT (EtM Sc Mac) qE qV A ≤ qV * advSUF Mac (intRed Sc Mac qE qV A) := by
  let e : (A.Ω × (Sc.K × Mac.Kt) × (Fin qE → Sc.ρ)) × Fin qV ≃
      (A.Ω × Sc.K × (Fin qE → Sc.ρ) × Fin qV) × Mac.Kt :=
    { toFun := fun p => ((p.1.1, p.1.2.1.1, p.1.2.2, p.2), p.1.2.1.2)
      invFun := fun p => ((p.1.1, (p.1.2.1, p.2), p.1.2.2.1), p.1.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold advINT advSUF
  apply prob_guess qV e
  rintro ⟨ω, ⟨ke, kt⟩, r⟩ hw
  obtain ⟨j, -, hj, ct, h1, h2, h3⟩ :=
    sim_int Sc Mac qE qV ke kt r hSE hMAC (A.comp ω) 0 [] 0 (by simp) hw
  refine ⟨⟨j, hj⟩, ?_⟩
  show sufWins Mac (intRed Sc Mac qE qV A) ((ω, ke, r, ⟨j, hj⟩), kt)
  unfold sufWins
  simp only [intRed]
  revert h1 h2 h3
  generalize (simInt Sc Mac qE qV ke r j (A.comp ω) 0 [] 0).run (sufO Mac kt) [] = res
  obtain ⟨o, L⟩ := res
  rintro h1 h2 h3
  simp only at h1 h3
  subst h1
  exact ⟨h2, h3⟩

end CityEtM

namespace CityEtM

theorem etm_cca' (Sc : SE) (Mac : MAC Sc.C) (qE qD : ℕ)
    (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt c, Mac.vrfy kt c (Mac.tag kt c) = true)
    (A : OAdv (((EtM Sc Mac).M × (EtM Sc Mac).M) ⊕ (EtM Sc Mac).C)
      (Option (EtM Sc Mac).C ⊕ Option (EtM Sc Mac).M) Bool) :
    advCCA (EtM Sc Mac) qE qD A ≤
      advCPA Sc qE (cpaRed Sc Mac (cpaOfCca (EtM Sc Mac) A)) +
        2 * qD * advSUF Mac (intRed Sc Mac qE qD (intOfCca (EtM Sc Mac) A)) := by
  have h1 := ae_cca' (EtM Sc Mac) qE qD A
  have h2 := etm_cpa' Sc Mac qE (cpaOfCca (EtM Sc Mac) A)
  have h3 := etm_int' Sc Mac qE qD hSE hMAC (intOfCca (EtM Sc Mac) A)
  rw [h2] at h1
  nlinarith

end CityEtM

open CityEtM in
theorem solution (Sc : SE) (Mac : MAC Sc.C) (qE qD : ℕ)
    (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt c, Mac.vrfy kt c (Mac.tag kt c) = true)
    (A : OAdv (((EtM Sc Mac).M × (EtM Sc Mac).M) ⊕ (EtM Sc Mac).C)
      (Option (EtM Sc Mac).C ⊕ Option (EtM Sc Mac).M) Bool) :
    advCCA (EtM Sc Mac) qE qD A ≤
      advCPA Sc qE (cpaRed Sc Mac (cpaOfCca (EtM Sc Mac) A)) +
        2 * qD * advSUF Mac (intRed Sc Mac qE qD (intOfCca (EtM Sc Mac) A)) :=
  CityEtM.etm_cca' Sc Mac qE qD hSE hMAC A
