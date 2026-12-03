-- Prove2me | solution 1 for CityCS.cs_real
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:30:48.012587+00:00
-- url     : https://prove2.me/submissions/639e0248-3856-4cba-a9d2-9094d82c4622

import Mathlib
import Definitions.hex_a2.hex_e4.Def_CityCS

namespace CityCS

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

/-! ## exponent arithmetic -/

section Group

variable {G : Type} [CommGroup G] [Fintype G]

lemma pw_add (x : G) (a b : Zq G) : pw x (a + b) = pw x a * pw x b := by
  unfold pw
  rw [ZMod.val_add, pow_mod_card, pow_add]

lemma pw_mul (x : G) (a b : Zq G) : pw x (a * b) = pw (pw x a) b := by
  unfold pw
  rw [ZMod.val_mul, pow_mod_card, pow_mul]

lemma pw_mul_base (x y : G) (a : Zq G) : pw (x * y) a = pw x a * pw y a := by
  unfold pw; rw [mul_pow]

lemma pw_zero (x : G) : pw x 0 = 1 := by simp [pw]

lemma pw_one_base (a : Zq G) : pw (1 : G) a = 1 := by simp [pw]

lemma pw_neg (x : G) (a : Zq G) : pw x (-a) = (pw x a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pw_add, neg_add_cancel, pw_zero]

lemma pw_inv_base (x : G) (a : Zq G) : pw x⁻¹ a = (pw x a)⁻¹ := by
  unfold pw; rw [inv_pow]

lemma pw_sub (x : G) (a b : Zq G) : pw x (a - b) = pw x a * (pw x b)⁻¹ := by
  rw [sub_eq_add_neg, pw_add, pw_neg]

lemma pw_comm (x : G) (a b : Zq G) : pw (pw x a) b = pw (pw x b) a := by
  rw [← pw_mul, ← pw_mul, mul_comm]

/-- in a group of prime order, exponentiation of `y ≠ 1` is injective. -/
lemma pw_injective (hG : (Fintype.card G).Prime) {y : G} (hy : y ≠ 1) :
    Function.Injective (pw y) := by
  intro a b hab
  unfold pw at hab
  have ho : orderOf y = Fintype.card G := by
    have := orderOf_dvd_card (x := y)
    rcases (Nat.dvd_prime hG).1 this with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hy
    · exact h
  rw [pow_eq_pow_iff_modEq, ho] at hab
  apply ZMod.val_injective
  have h1 := a.val_lt
  have h2 := b.val_lt
  unfold Nat.ModEq at hab
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hab

lemma pw_bijective (hG : (Fintype.card G).Prime) {g : G} (hg : g ≠ 1) :
    Function.Bijective (pw g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨pw_injective hG hg, by simp [Zq, ZMod.card]⟩

end Group

end CityCS


namespace CityCS

open Finset

/-! ## generic relational simulation -/

lemma run_rel {Q R α S S' : Type} (O : S → Q → R × S) (O' : S' → Q → R × S')
    (Rel : S → S' → Prop)
    (h : ∀ s s' q, Rel s s' → (O s q).1 = (O' s' q).1 ∧ Rel (O s q).2 (O' s' q).2) :
    ∀ (c : OComp Q R α) (s : S) (s' : S'), Rel s s' →
      (c.run O s).1 = (c.run O' s').1 ∧ Rel (c.run O s).2 (c.run O' s').2
  | .ret a, s, s', hs => ⟨rfl, hs⟩
  | .query q k, s, s', hs => by
    simp only [OComp.run]
    obtain ⟨h1, h2⟩ := h s s' q hs
    rw [h1]
    exact run_rel O O' Rel h _ _ _ h2

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {HK : Type}

abbrev CT (G : Type) := G × G × G × G
abbrev X4 (G : Type) [Fintype G] := Zq G × Zq G × Zq G × Zq G

def trip (c : CT G) : G × G × G := (c.1, c.2.1, c.2.2.1)

/-- the Cramer–Shoup check accepts `c` under secret `x`. -/
abbrev acc (H : HK → G × G × G → Zq G) (k : HK) (x : X4 G) (c : CT G) : Prop :=
  csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 (H k (trip c)) c.1 c.2.1 = c.2.2.2

/-- parameters of the proof oracle. -/
structure Prm (G HK : Type) [Fintype G] where
  k : HK
  w : Zq G
  x : X4 G
  u1 : G
  u2 : G
  E : G → G
  D : G → G → G → G
  rj : Bool
  b : Bool

abbrev PS (G : Type) := (Option (CT G) × ℕ) × List (Bool × CT G)

variable (H : HK → G × G × G → Zq G) (qD : ℕ)

/-- the proof oracle: like the CCA oracle, but it records every in-budget, non-challenge
decryption query with `a₂ ≠ a₁^w` (tagged by "before the challenge"); in reject mode such
queries are answered `none`. -/
def PO (P : Prm G HK) : PS G → CSQ G → CSR G × PS G
  | ((none, v), L), .inl mm =>
    (.inl (some (P.u1, P.u2, P.E (if P.b then mm.2 else mm.1),
        csCheck P.x.1 P.x.2.1 P.x.2.2.1 P.x.2.2.2
          (H P.k (P.u1, P.u2, P.E (if P.b then mm.2 else mm.1))) P.u1 P.u2)),
      ((some (P.u1, P.u2, P.E (if P.b then mm.2 else mm.1),
        csCheck P.x.1 P.x.2.1 P.x.2.2.1 P.x.2.2.2
          (H P.k (P.u1, P.u2, P.E (if P.b then mm.2 else mm.1))) P.u1 P.u2), v), L))
  | ((some c, v), L), .inl _ => (.inl none, ((some c, v), L))
  | ((ch, v), L), .inr c =>
    if v < qD then
      if ch = some c then (.inr none, ((ch, v + 1), L)) else
      if c.2.1 = pw c.1 P.w then
        (.inr (if acc H P.k P.x c then some (P.D c.1 c.2.1 c.2.2.1) else none), ((ch, v + 1), L))
      else
        (.inr (if P.rj then none else
            if acc H P.k P.x c then some (P.D c.1 c.2.1 c.2.2.1) else none),
          ((ch, v + 1), L ++ [(ch.isNone, c)]))
    else (.inr none, ((ch, v), L))

lemma PO_chal (P : Prm G HK) (s : PS G) (q : CSQ G) (c : CT G) (hs : s.1.1 = some c) :
    (PO H qD P s q).2.1.1 = some c ∧ (∀ e ∈ (PO H qD P s q).2.2, e ∈ s.2 ∨ e.1 = false) := by
  obtain ⟨⟨ch, v⟩, L⟩ := s
  simp only at hs; subst hs
  rcases q with mm | d
  · simp [PO]
  · simp only [PO]
    split_ifs <;> simp_all

lemma run_chal (P : Prm G HK) : ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G) (c : CT G),
    s.1.1 = some c → (comp.run (PO H qD P) s).2.1.1 = some c ∧
      (∀ e ∈ (comp.run (PO H qD P) s).2.2, e ∈ s.2 ∨ e.1 = false)
  | .ret _, s, c, hs => ⟨hs, fun e he => Or.inl he⟩
  | .query q k, s, c, hs => by
    simp only [OComp.run]
    obtain ⟨h1, h2⟩ := PO_chal H qD P s q c hs
    obtain ⟨h3, h4⟩ := run_chal P (k (PO H qD P s q).1) _ c h1
    refine ⟨h3, fun e he => ?_⟩
    rcases h4 e he with h | h
    · exact h2 e h
    · exact Or.inr h

lemma PO_mono (P : Prm G HK) (s : PS G) (q : CSQ G) : ∀ e ∈ s.2, e ∈ (PO H qD P s q).2.2 := by
  obtain ⟨⟨ch, v⟩, L⟩ := s
  intro e he
  rcases q with mm | d
  · rcases ch with _ | c <;> simpa [PO] using he
  · simp only [PO]
    split_ifs <;> simp_all

lemma run_mono (P : Prm G HK) : ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G),
    ∀ e ∈ s.2, e ∈ (comp.run (PO H qD P) s).2.2
  | .ret _, s => fun e he => he
  | .query q k, s => fun e he => by
    simp only [OComp.run]
    exact run_mono P _ _ e (PO_mono H qD P s q e he)

lemma PO_len (P : Prm G HK) (s : PS G) (q : CSQ G) (h1 : s.2.length ≤ s.1.2)
    (h2 : s.1.2 ≤ qD) : (PO H qD P s q).2.2.length ≤ (PO H qD P s q).2.1.2 ∧
      (PO H qD P s q).2.1.2 ≤ qD := by
  obtain ⟨⟨ch, v⟩, L⟩ := s
  simp only at h1 h2
  rcases q with mm | d
  · rcases ch with _ | c <;> simp [PO] <;> omega
  · simp only [PO]
    split_ifs <;> simp_all <;> omega

lemma run_len (P : Prm G HK) : ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G),
    s.2.length ≤ s.1.2 → s.1.2 ≤ qD → (comp.run (PO H qD P) s).2.2.length ≤ qD
  | .ret _, s => fun h1 h2 => h1.trans h2
  | .query q k, s => fun h1 h2 => by
    simp only [OComp.run]
    obtain ⟨h3, h4⟩ := PO_len H qD P s q h1 h2
    exact run_len P _ _ h3 h4


/-! ## full mode versus reject mode -/

lemma PO_agree_step (P : Prm G HK) (hrj : P.rj = true) (s : PS G) (q : CSQ G)
    (h : ∀ e ∈ (PO H qD P s q).2.2, ¬ acc H P.k P.x e.2) :
    PO H qD { P with rj := false } s q = PO H qD P s q := by
  obtain ⟨⟨ch, v⟩, L⟩ := s
  rcases q with mm | c
  · rcases ch with _ | c0 <;> rfl
  · simp only [PO] at h ⊢
    by_cases h1 : v < qD
    · by_cases h2 : ch = some c
      · simp [h1, h2]
      · by_cases h3 : c.2.1 = pw c.1 P.w
        · simp [h1, h2, h3]
        · simp only [h1, h2, h3, if_true, if_false, hrj] at h ⊢
          have : ¬ acc H P.k P.x c := h (ch.isNone, c) (by simp)
          simp [this]
    · simp [h1]

lemma run_agree (P : Prm G HK) (hrj : P.rj = true) :
    ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G),
      (∀ e ∈ (comp.run (PO H qD P) s).2.2, ¬ acc H P.k P.x e.2) →
      comp.run (PO H qD { P with rj := false }) s = comp.run (PO H qD P) s
  | .ret _, s, _ => rfl
  | .query q k, s, h => by
    simp only [OComp.run] at h ⊢
    have hstep := PO_agree_step H qD P hrj s q
      (fun e he => h e (run_mono H qD P _ _ e he))
    rw [hstep]
    exact run_agree P hrj _ _ h

/-- in reject mode only the values of `D` on valid ciphertexts matter. -/
lemma PO_D (P : Prm G HK) (hrj : P.rj = true) (D' : G → G → G → G)
    (hD : ∀ a e, P.D a (pw a P.w) e = D' a (pw a P.w) e) :
    PO H qD { P with D := D' } = PO H qD P := by
  funext s q
  obtain ⟨⟨ch, v⟩, L⟩ := s
  rcases q with mm | c
  · rcases ch with _ | c0 <;> rfl
  · simp only [PO, hrj]
    split_ifs with h1 h2 h3 <;> try rfl
    · obtain ⟨a1, a2, e, w⟩ := c
      simp only at h3; subst h3
      simp [hD]

/-! ## the run up to the challenge -/

/-- run until the first left-or-right query; returns its message pair. -/
def preRun (P : Prm G HK) : OComp (CSQ G) (CSR G) Bool → PS G → Option (G × G) × PS G
  | .ret _, s => (none, s)
  | .query (.inl mm) _, s => (some mm, s)
  | .query (.inr c) k, s => preRun P (k (PO H qD P s (.inr c)).1) (PO H qD P s (.inr c)).2

lemma PO_dec_chal (P : Prm G HK) (s : PS G) (c : CT G) :
    (PO H qD P s (.inr c)).2.1.1 = s.1.1 := by
  obtain ⟨⟨ch, v⟩, L⟩ := s
  simp only [PO]; split_ifs <;> rfl

lemma pre_entries (P : Prm G HK) : ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G),
    s.1.1 = none → ∀ e ∈ (comp.run (PO H qD P) s).2.2, e.1 = true →
      e ∈ (preRun H qD P comp s).2.2
  | .ret _, s, _ => fun e he _ => he
  | .query (.inl mm) k, s, hs => fun e he ht => by
    simp only [OComp.run] at he
    simp only [preRun]
    obtain ⟨⟨ch, v⟩, L⟩ := s
    simp only at hs; subst hs
    obtain ⟨-, h2⟩ := run_chal H qD P (k (PO H qD P ((none, v), L) (.inl mm)).1)
      (PO H qD P ((none, v), L) (.inl mm)).2 _ rfl
    rcases h2 e he with h | h
    · simpa [PO] using h
    · rw [h] at ht; exact absurd ht (by decide)
  | .query (.inr c) k, s, hs => fun e he ht => by
    simp only [OComp.run] at he
    simp only [preRun]
    exact pre_entries P _ _ (by rw [PO_dec_chal]; exact hs) e he ht

lemma preRun_congr (P P' : Prm G HK) (h : ∀ s c, PO H qD P s (.inr c) = PO H qD P' s (.inr c)) :
    ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G), preRun H qD P comp s = preRun H qD P' comp s
  | .ret _, s => rfl
  | .query (.inl mm) _, s => rfl
  | .query (.inr c) k, s => by
    simp only [preRun]; rw [h s c]; exact preRun_congr P P' h _ _

/-! ## changing the challenge mask `E` -/

lemma run_E_some (P : Prm G HK) (E' : G → G) : ∀ (comp : OComp (CSQ G) (CSR G) Bool)
    (s : PS G) (c : CT G), s.1.1 = some c →
      comp.run (PO H qD P) s = comp.run (PO H qD { P with E := E' }) s
  | .ret _, s, c, _ => rfl
  | .query q k, s, c, hs => by
    have hstep : PO H qD P s q = PO H qD { P with E := E' } s q := by
      obtain ⟨⟨ch, v⟩, L⟩ := s
      simp only at hs; subst hs
      rcases q with mm | d
      · rfl
      · simp only [PO]
    simp only [OComp.run]
    rw [← hstep]
    exact run_E_some P E' _ _ c (PO_chal H qD P s q c hs).1

lemma run_E (P : Prm G HK) (E' : G → G) : ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G),
    s.1.1 = none →
    (∀ mm, (preRun H qD P comp s).1 = some mm →
      P.E (if P.b then mm.2 else mm.1) = E' (if P.b then mm.2 else mm.1)) →
      comp.run (PO H qD P) s = comp.run (PO H qD { P with E := E' }) s
  | .ret _, s, _, _ => rfl
  | .query (.inl mm) k, s, hs, hE => by
    obtain ⟨⟨ch, v⟩, L⟩ := s
    simp only at hs; subst hs
    have hm := hE mm (by simp [preRun])
    have hstep : PO H qD P ((none, v), L) (.inl mm) =
        PO H qD { P with E := E' } ((none, v), L) (.inl mm) := by
      simp only [PO, hm]
    simp only [OComp.run]
    rw [← hstep]
    exact run_E_some H qD P E' _ _ _ rfl
  | .query (.inr c) k, s, hs, hE => by
    have hstep : PO H qD P s (.inr c) = PO H qD { P with E := E' } s (.inr c) := by
      obtain ⟨⟨ch, v⟩, L⟩ := s
      simp only [PO]
    simp only [OComp.run]
    rw [← hstep]
    exact run_E P E' _ _ (by rw [PO_dec_chal]; exact hs) (by simpa [preRun] using hE)

end CityCS


namespace CityCS

open Finset

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {HK : Type}

/-! ## algebra of the check value -/

lemma csCheck_valid (x1 x2 y1 y2 α w : Zq G) (a : G) :
    csCheck x1 x2 y1 y2 α a (pw a w) = pw a ((x1 + w * x2) + α * (y1 + w * y2)) := by
  unfold csCheck
  rw [← pw_mul, ← pw_add]
  congr 1; ring

def preShift (w l : Zq G) (x : X4 G) : X4 G := (x.1 - w * l, x.2.1 + l, x.2.2.1, x.2.2.2)

def postShift (w a l : Zq G) (x : X4 G) : X4 G :=
  (x.1 + l * w * a, x.2.1 - l * a, x.2.2.1 - l * w, x.2.2.2 + l)

/-- the two pk exponents. -/
def X1 (w : Zq G) (x : X4 G) : Zq G := x.1 + w * x.2.1
def Y1 (w : Zq G) (x : X4 G) : Zq G := x.2.2.1 + w * x.2.2.2

lemma X1_pre (w l : Zq G) (x : X4 G) : X1 w (preShift w l x) = X1 w x := by
  simp only [X1, preShift]; ring
lemma Y1_pre (w l : Zq G) (x : X4 G) : Y1 w (preShift w l x) = Y1 w x := by
  simp only [Y1, preShift]
lemma X1_post (w a l : Zq G) (x : X4 G) : X1 w (postShift w a l x) = X1 w x := by
  simp only [X1, postShift]; ring
lemma Y1_post (w a l : Zq G) (x : X4 G) : Y1 w (postShift w a l x) = Y1 w x := by
  simp only [Y1, postShift]; ring

lemma check_post_same (w a l : Zq G) (x : X4 G) (u1 u2 : G) :
    csCheck (postShift w a l x).1 (postShift w a l x).2.1 (postShift w a l x).2.2.1
      (postShift w a l x).2.2.2 a u1 u2 = csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 a u1 u2 := by
  unfold csCheck postShift
  simp only
  congr 2 <;> ring

lemma check_pre (w l : Zq G) (x : X4 G) (α : Zq G) (a1 a2 : G) :
    csCheck (preShift w l x).1 (preShift w l x).2.1 (preShift w l x).2.2.1
      (preShift w l x).2.2.2 α a1 a2 =
      csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 α a1 a2 * pw (a2 * (pw a1 w)⁻¹) l := by
  unfold csCheck preShift
  simp only
  rw [show x.1 - w * l + x.2.2.1 * α = (x.1 + x.2.2.1 * α) + -(w * l) by ring,
    show x.2.1 + l + x.2.2.2 * α = (x.2.1 + x.2.2.2 * α) + l by ring,
    pw_add a1 (x.1 + x.2.2.1 * α) (-(w * l)), pw_add a2 (x.2.1 + x.2.2.2 * α) l,
    pw_neg a1 (w * l), pw_mul a1 w l, pw_mul_base a2 (pw a1 w)⁻¹ l]
  rw [pw_inv_base (pw a1 w) l]
  simp only [mul_comm, mul_left_comm, mul_assoc]

lemma check_post (w a l : Zq G) (x : X4 G) (α : Zq G) (a1 a2 : G) :
    csCheck (postShift w a l x).1 (postShift w a l x).2.1 (postShift w a l x).2.2.1
      (postShift w a l x).2.2.2 α a1 a2 =
      csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 α a1 a2 * pw (a2 * (pw a1 w)⁻¹) (l * (α - a)) := by
  unfold csCheck postShift
  simp only
  rw [show x.1 + l * w * a + (x.2.2.1 - l * w) * α = (x.1 + x.2.2.1 * α) + -(w * (l * (α - a)))
      by ring,
    show x.2.1 - l * a + (x.2.2.2 + l) * α = (x.2.1 + x.2.2.2 * α) + l * (α - a) by ring,
    pw_add a1 (x.1 + x.2.2.1 * α) (-(w * (l * (α - a)))),
    pw_add a2 (x.2.1 + x.2.2.2 * α) (l * (α - a)),
    pw_neg a1 (w * (l * (α - a))), pw_mul a1 w (l * (α - a)),
    pw_mul_base a2 (pw a1 w)⁻¹ (l * (α - a)), pw_inv_base (pw a1 w) (l * (α - a))]
  simp only [mul_comm, mul_left_comm, mul_assoc]


/-! ## counting -/

lemma line_count {F X : Type} [Fintype F] [Fintype X] [DecidableEq X] (T : F → X → X)
    (hT : ∀ l, Function.Injective (T l)) (B : X → Prop) [DecidablePred B] (m : ℕ)
    (hB : ∀ x, (univ.filter (fun l => B (T l x))).card ≤ m) :
    Fintype.card F * (univ.filter B).card ≤ m * Fintype.card X := by
  classical
  have h1 : ∀ l, (univ.filter (fun x => B (T l x))).card = (univ.filter B).card := by
    intro l
    have hbij : Function.Bijective (T l) := (hT l).bijective_of_finite
    rw [← Finset.card_map ⟨T l, hT l⟩]
    congr 1
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hbij.2 y
      exact ⟨x, hy, rfl⟩
  calc Fintype.card F * (univ.filter B).card
      = ∑ l : F, (univ.filter (fun x => B (T l x))).card := by
        simp [h1, Finset.card_univ]
    _ = ∑ x : X, (univ.filter (fun l => B (T l x))).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, m := Finset.sum_le_sum (fun x _ => hB x)
    _ = m * Fintype.card X := by simp [Finset.card_univ, mul_comm]

lemma card_exists_le {F β : Type} [Fintype F] [DecidableEq F] (Q : F → β → Prop)
    [∀ l e, Decidable (Q l e)] :
    ∀ (L : List β), (∀ e ∈ L, ∀ l1 l2, Q l1 e → Q l2 e → l1 = l2) →
      (univ.filter (fun l => ∃ e ∈ L, Q l e)).card ≤ L.length
  | [], _ => by simp
  | a :: L, h => by
    have hsub : univ.filter (fun l => ∃ e ∈ a :: L, Q l e) ⊆
        univ.filter (fun l => Q l a) ∪ univ.filter (fun l => ∃ e ∈ L, Q l e) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        exists_eq_or_imp, Finset.mem_union] at hl ⊢
      exact hl
    have h1 : (univ.filter (fun l => Q l a)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro l1 hl1 l2 hl2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
      exact h a (by simp) l1 l2 hl1 hl2
    have h2 := card_exists_le Q L (fun e he => h e (by simp [he]))
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 1 + L.length := by omega
      _ = (a :: L).length := by simp [add_comm]

lemma card_exists_le' {F β : Type} [Fintype F] [DecidableEq F] (Q : F → β → Prop)
    (L : List β) (h : ∀ e ∈ L, ∀ l1 l2, Q l1 e → Q l2 e → l1 = l2)
    [DecidablePred (fun l => ∃ e ∈ L, Q l e)] :
    (univ.filter (fun l => ∃ e ∈ L, Q l e)).card ≤ L.length := by
  classical
  convert card_exists_le Q L h

lemma prob_line {O X F : Type} [Fintype O] [Fintype X] [Fintype F] (E : O → X → Prop)
    (m : ℕ) (hF : 0 < Fintype.card F)
    (h : ∀ o, ∀ [DecidablePred (E o)],
      Fintype.card F * (univ.filter (E o)).card ≤ m * Fintype.card X) :
    prob (fun p : O × X => E p.1 p.2) ≤ m / Fintype.card F := by
  classical
  rw [prob_eq_card]
  have hc : (univ.filter (fun p : O × X => E p.1 p.2)).card =
      ∑ o : O, (univ.filter (E o)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.card_filter]
  rw [hc, Fintype.card_prod]
  rcases Nat.eq_zero_or_pos (Fintype.card O * Fintype.card X) with h0 | h0
  · rw [h0]; simp; positivity
  have hF' : (0:ℝ) < Fintype.card F := by exact_mod_cast hF
  rw [div_le_div_iff₀ (by exact_mod_cast h0) hF']
  have : (∑ o : O, (univ.filter (E o)).card) * Fintype.card F ≤
      m * (Fintype.card O * Fintype.card X) := by
    rw [Finset.sum_mul]
    calc ∑ o : O, (univ.filter (E o)).card * Fintype.card F
        ≤ ∑ _o : O, m * Fintype.card X := Finset.sum_le_sum (fun o _ => by
          rw [mul_comm]; exact h o)
      _ = _ := by simp [Finset.card_univ]; ring
  exact_mod_cast this

/-! ## invariance of runs under changes of the secret `x` -/

variable (H : HK → G × G × G → Zq G) (qD : ℕ)

lemma acc_valid_iff (k : HK) (w : Zq G) (x x' : X4 G) (hX : X1 w x = X1 w x')
    (hY : Y1 w x = Y1 w x') (c : CT G) (hc : c.2.1 = pw c.1 w) :
    acc H k x c ↔ acc H k x' c := by
  obtain ⟨a1, a2, e, v⟩ := c
  simp only at hc; subst hc
  simp only [acc, trip, csCheck_valid]
  simp only [X1, Y1] at hX hY
  rw [hX, hY]

lemma PO_x_dec (P : Prm G HK) (hrj : P.rj = true) (x' : X4 G) (hX : X1 P.w P.x = X1 P.w x')
    (hY : Y1 P.w P.x = Y1 P.w x') (s : PS G) (c : CT G) :
    PO H qD P s (.inr c) = PO H qD { P with x := x' } s (.inr c) := by
  obtain ⟨⟨ch, v⟩, L⟩ := s
  simp only [PO, hrj]
  by_cases h1 : v < qD
  · by_cases h2 : ch = some c
    · simp [h1, h2]
    · by_cases h3 : c.2.1 = pw c.1 P.w
      · have := acc_valid_iff H P.k P.w P.x x' hX hY c h3
        simp only [h1, h2, h3, if_true, if_false]
        by_cases h4 : acc H P.k P.x c
        · rw [if_pos h4, if_pos (this.1 h4)]
        · rw [if_neg h4, if_neg (fun h => h4 (this.2 h))]
      · simp [h1, h2, h3]
  · simp [h1]

lemma run_x (P : Prm G HK) (hrj : P.rj = true) (x' : X4 G) (hX : X1 P.w P.x = X1 P.w x')
    (hY : Y1 P.w P.x = Y1 P.w x') :
    ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G),
      (∀ c, (comp.run (PO H qD P) s).2.1.1 = some c →
        csCheck P.x.1 P.x.2.1 P.x.2.2.1 P.x.2.2.2 (H P.k (trip c)) P.u1 P.u2 =
          csCheck x'.1 x'.2.1 x'.2.2.1 x'.2.2.2 (H P.k (trip c)) P.u1 P.u2) →
      comp.run (PO H qD P) s = comp.run (PO H qD { P with x := x' }) s
  | .ret _, s, _ => rfl
  | .query (.inr c) k, s, hv => by
    simp only [OComp.run] at hv ⊢
    rw [← PO_x_dec H qD P hrj x' hX hY s c]
    exact run_x P hrj x' hX hY _ _ hv
  | .query (.inl mm) k, s, hv => by
    obtain ⟨⟨ch, v⟩, L⟩ := s
    rcases ch with _ | c0
    · simp only [OComp.run] at hv ⊢
      have hfin := (run_chal H qD P (k (PO H qD P ((none, v), L) (.inl mm)).1)
        (PO H qD P ((none, v), L) (.inl mm)).2 _ rfl).1
      have hc := hv _ hfin
      have hstep : PO H qD P ((none, v), L) (.inl mm) =
          PO H qD { P with x := x' } ((none, v), L) (.inl mm) := by
        simp only [PO, trip] at hc ⊢
        rw [hc]
      rw [← hstep]
      exact run_x P hrj x' hX hY _ _ hv
    · simp only [OComp.run] at hv ⊢
      have hstep : PO H qD P ((some c0, v), L) (.inl mm) =
          PO H qD { P with x := x' } ((some c0, v), L) (.inl mm) := rfl
      rw [← hstep]
      exact run_x P hrj x' hX hY _ _ hv

lemma preRun_x (P : Prm G HK) (hrj : P.rj = true) (x' : X4 G) (hX : X1 P.w P.x = X1 P.w x')
    (hY : Y1 P.w P.x = Y1 P.w x') (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G) :
    preRun H qD P comp s = preRun H qD { P with x := x' } comp s :=
  preRun_congr H qD _ _ (fun s c => PO_x_dec H qD P hrj x' hX hY s c) comp s

/-! ## state invariants -/

lemma run_pres (P : Prm G HK) (I : PS G → Prop) (h : ∀ s q, I s → I (PO H qD P s q).2) :
    ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G), I s → I (comp.run (PO H qD P) s).2
  | .ret _, s, hs => hs
  | .query q k, s, hs => by
    simp only [OComp.run]; exact run_pres P I h _ _ (h s q hs)

lemma preRun_pres (P : Prm G HK) (I : PS G → Prop) (h : ∀ s q, I s → I (PO H qD P s q).2) :
    ∀ (comp : OComp (CSQ G) (CSR G) Bool) (s : PS G), I s → I (preRun H qD P comp s).2
  | .ret _, s, hs => hs
  | .query (.inl _) _, s, hs => hs
  | .query (.inr c) k, s, hs => by
    simp only [preRun]; exact preRun_pres P I h _ _ (h s _ hs)

/-- the recorded entries are invalid and at most `qD` many. -/
def Good (w : Zq G) (s : PS G) : Prop :=
  s.2.length ≤ s.1.2 ∧ s.1.2 ≤ qD ∧ ∀ e ∈ s.2, e.2.2.1 ≠ pw e.2.1 w

lemma PO_good (P : Prm G HK) (s : PS G) (q : CSQ G) (hs : Good qD P.w s) :
    Good qD P.w (PO H qD P s q).2 := by
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨h4, h5⟩ := PO_len H qD P s q h1 h2
  refine ⟨h4, h5, ?_⟩
  obtain ⟨⟨ch, v⟩, L⟩ := s
  intro e he
  rcases q with mm | c
  · rcases ch with _ | c0 <;> simp [PO] at he <;> exact h3 e he
  · by_cases g1 : v < qD
    · by_cases g2 : ch = some c
      · simp only [PO, g1, g2, if_true] at he; exact h3 e he
      · by_cases g3 : c.2.1 = pw c.1 P.w
        · simp only [PO, g1, g2, g3, if_true, if_false] at he; exact h3 e he
        · simp only [PO, g1, g2, g3, if_true, if_false, List.mem_append,
            List.mem_singleton] at he
          rcases he with he | he
          · exact h3 e he
          · subst he; exact g3
    · simp only [PO, g1, if_false] at he; exact h3 e he

lemma good_init (w : Zq G) : Good qD w (((none, 0), []) : PS G) := by
  simp [Good]

end CityCS


namespace CityCS

open Finset

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {HK : Type}
variable (H : HK → G × G × G → Zq G) (qD : ℕ)

lemma preShift_inj (w l : Zq G) : Function.Injective (preShift w l) := by
  intro x x' h
  simp only [preShift, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext <;> simp_all

lemma postShift_inj (w a l : Zq G) : Function.Injective (postShift w a l) := by
  intro x x' h
  simp only [postShift, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext <;> simp_all

lemma y_ne_one {a1 a2 : G} {w : Zq G} (h : a2 ≠ pw a1 w) : a2 * (pw a1 w)⁻¹ ≠ 1 := by
  intro h'; exact h (mul_inv_eq_one.1 h')

section Generic

variable (P0 : Prm G HK) (hrj : P0.rj = true) {PK : Type} (pk : X4 G → PK)
  (cmp : PK → OComp (CSQ G) (CSR G) Bool)
  (hpk : ∀ x x', X1 P0.w x = X1 P0.w x' → Y1 P0.w x = Y1 P0.w x' → pk x = pk x')

/-- the reject-mode run as a function of the secret `x`. -/
def runX (x : X4 G) : Bool × PS G :=
  (cmp (pk x)).run (PO H qD { P0 with x := x }) ((none, 0), [])

def preX (x : X4 G) : Option (G × G) × PS G :=
  preRun H qD { P0 with x := x } (cmp (pk x)) ((none, 0), [])

/-- the challenge hash value of a run (`0` if there is no challenge). -/
def αs (x : X4 G) : Zq G :=
  match (runX H qD P0 pk cmp x).2.1.1 with
  | some c => H P0.k (trip c)
  | none => 0

include hrj hpk in
lemma preX_shift (x : X4 G) (l : Zq G) :
    preX H qD P0 pk cmp (preShift P0.w l x) = preX H qD P0 pk cmp x := by
  unfold preX
  rw [hpk (preShift P0.w l x) x (X1_pre _ _ _) (Y1_pre _ _ _)]
  exact (preRun_x H qD { P0 with x := x } hrj (preShift P0.w l x) (X1_pre _ _ _).symm
    (Y1_pre _ _ _).symm _ _).symm

lemma good_preX (x : X4 G) : Good qD P0.w (preX H qD P0 pk cmp x).2 :=
  preRun_pres H qD { P0 with x := x } (Good qD P0.w)
    (fun s q hs => PO_good H qD { P0 with x := x } s q hs) _ _ (good_init qD P0.w)

lemma good_runX (x : X4 G) : Good qD P0.w (runX H qD P0 pk cmp x).2 :=
  run_pres H qD { P0 with x := x } (Good qD P0.w)
    (fun s q hs => PO_good H qD { P0 with x := x } s q hs) _ _ (good_init qD P0.w)

/-- one invalid ciphertext is accepted for at most one point of a pre-shift line. -/
lemma uniq_pre (hG : (Fintype.card G).Prime) (x : X4 G) (c : CT G)
    (hc : c.2.1 ≠ pw c.1 P0.w) (l1 l2 : Zq G)
    (h1 : acc H P0.k (preShift P0.w l1 x) c) (h2 : acc H P0.k (preShift P0.w l2 x) c) :
    l1 = l2 := by
  simp only [acc] at h1 h2
  rw [check_pre] at h1 h2
  have := h1.trans h2.symm
  exact pw_injective hG (y_ne_one hc) (mul_left_cancel this)

open Classical in
include hrj hpk in
theorem bad_pre (hG : (Fintype.card G).Prime) :
    Fintype.card (Zq G) *
      (univ.filter (fun x : X4 G => ∃ e ∈ (preX H qD P0 pk cmp x).2.2, acc H P0.k x e.2)).card
      ≤ qD * Fintype.card (X4 G) := by
  classical
  have key := line_count (fun l x => preShift P0.w l x) (fun l => preShift_inj P0.w l)
    (fun x : X4 G => ∃ e ∈ (preX H qD P0 pk cmp x).2.2, acc H P0.k x e.2) qD ?_
  · exact key
  intro x
  have hL : ∀ l, (preX H qD P0 pk cmp (preShift P0.w l x)).2.2 = (preX H qD P0 pk cmp x).2.2 :=
    fun l => by rw [preX_shift H qD P0 hrj pk cmp hpk]
  have hset : (univ.filter (fun l => ∃ e ∈ (preX H qD P0 pk cmp (preShift P0.w l x)).2.2,
      acc H P0.k (preShift P0.w l x) e.2)) = univ.filter (fun l =>
        ∃ e ∈ (preX H qD P0 pk cmp x).2.2, acc H P0.k (preShift P0.w l x) e.2) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL]
  rw [hset]
  obtain ⟨g1, g2, g3⟩ := good_preX H qD P0 pk cmp x
  have hu : ∀ e ∈ (preX H qD P0 pk cmp x).2.2, ∀ l1 l2 : Zq G,
      acc H P0.k (preShift P0.w l1 x) e.2 → acc H P0.k (preShift P0.w l2 x) e.2 → l1 = l2 :=
    fun e he l1 l2 h1 h2 => uniq_pre H P0 hG x e.2 (g3 e he) l1 l2 h1 h2
  have hc := card_exists_le' (fun (l : Zq G) (e : Bool × CT G) =>
    acc H P0.k (preShift P0.w l x) e.2) _ hu
  exact hc.trans (g1.trans g2)

include hrj hpk in
lemma runX_post (x : X4 G) (l : Zq G) :
    runX H qD P0 pk cmp (postShift P0.w (αs H qD P0 pk cmp x) l x) = runX H qD P0 pk cmp x := by
  unfold runX
  rw [hpk (postShift P0.w _ l x) x (X1_post _ _ _ _) (Y1_post _ _ _ _)]
  refine (run_x H qD { P0 with x := x } hrj (postShift P0.w (αs H qD P0 pk cmp x) l x)
    (X1_post _ _ _ _).symm (Y1_post _ _ _ _).symm _ _ ?_).symm
  intro c hc
  have ha : αs H qD P0 pk cmp x = H P0.k (trip c) := by
    unfold αs runX; rw [hc]
  rw [ha]
  exact (check_post_same _ _ _ _ _ _).symm

include hrj hpk in
lemma αs_post (x : X4 G) (l : Zq G) :
    αs H qD P0 pk cmp (postShift P0.w (αs H qD P0 pk cmp x) l x) = αs H qD P0 pk cmp x := by
  have h := runX_post H qD P0 hrj pk cmp hpk x l
  generalize hy : postShift P0.w (αs H qD P0 pk cmp x) l x = y at h ⊢
  unfold αs; rw [h]

include hrj hpk in
lemma postT_inj (l : Zq G) :
    Function.Injective (fun x => postShift P0.w (αs H qD P0 pk cmp x) l x) := by
  intro x x' h
  simp only at h
  have ha : αs H qD P0 pk cmp x = αs H qD P0 pk cmp x' := by
    rw [← αs_post H qD P0 hrj pk cmp hpk x l, ← αs_post H qD P0 hrj pk cmp hpk x' l, h]
  rw [ha] at h
  exact postShift_inj _ _ _ h

lemma uniq_post (hG : (Fintype.card G).Prime) (x : X4 G) (a : Zq G) (c : CT G)
    (hc : c.2.1 ≠ pw c.1 P0.w) (hne : H P0.k (trip c) ≠ a) (l1 l2 : Zq G)
    (h1 : acc H P0.k (postShift P0.w a l1 x) c) (h2 : acc H P0.k (postShift P0.w a l2 x) c) :
    l1 = l2 := by
  haveI := Fact.mk hG
  simp only [acc] at h1 h2
  rw [check_post] at h1 h2
  have := h1.trans h2.symm
  have h3 := pw_injective hG (y_ne_one hc) (mul_left_cancel this)
  exact mul_right_cancel₀ (sub_ne_zero.2 hne) h3

open Classical in
include hrj hpk in
theorem bad_post (hG : (Fintype.card G).Prime) :
    Fintype.card (Zq G) *
      (univ.filter (fun x : X4 G => ∃ e ∈ (runX H qD P0 pk cmp x).2.2,
        acc H P0.k x e.2 ∧ H P0.k (trip e.2) ≠ αs H qD P0 pk cmp x)).card
      ≤ qD * Fintype.card (X4 G) := by
  have key := line_count (fun l x => postShift P0.w (αs H qD P0 pk cmp x) l x)
    (fun l => postT_inj H qD P0 hrj pk cmp hpk l)
    (fun x : X4 G => ∃ e ∈ (runX H qD P0 pk cmp x).2.2,
        acc H P0.k x e.2 ∧ H P0.k (trip e.2) ≠ αs H qD P0 pk cmp x) qD ?_
  · exact key
  intro x
  set a := αs H qD P0 pk cmp x with ha
  have hset : (univ.filter (fun l => ∃ e ∈ (runX H qD P0 pk cmp (postShift P0.w a l x)).2.2,
      acc H P0.k (postShift P0.w a l x) e.2 ∧
        H P0.k (trip e.2) ≠ αs H qD P0 pk cmp (postShift P0.w a l x))) =
      univ.filter (fun l => ∃ e ∈ (runX H qD P0 pk cmp x).2.2,
        acc H P0.k (postShift P0.w a l x) e.2 ∧ H P0.k (trip e.2) ≠ a) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha,
      runX_post H qD P0 hrj pk cmp hpk, αs_post H qD P0 hrj pk cmp hpk]
  rw [hset]
  obtain ⟨g1, g2, g3⟩ := good_runX H qD P0 pk cmp x
  have hu : ∀ e ∈ (runX H qD P0 pk cmp x).2.2, ∀ l1 l2 : Zq G,
      (acc H P0.k (postShift P0.w a l1 x) e.2 ∧ H P0.k (trip e.2) ≠ a) →
      (acc H P0.k (postShift P0.w a l2 x) e.2 ∧ H P0.k (trip e.2) ≠ a) → l1 = l2 :=
    fun e he l1 l2 h1 h2 => uniq_post H P0 hG x a e.2 (g3 e he) h1.2 l1 l2 h1.1 h2.1
  have hc := card_exists_le' (fun (l : Zq G) (e : Bool × CT G) =>
    acc H P0.k (postShift P0.w a l x) e.2 ∧ H P0.k (trip e.2) ≠ a) _ hu
  exact hc.trans (g1.trans g2)

include hrj hpk in
lemma runX_pre_real (hu2 : P0.u2 = pw P0.u1 P0.w) (x : X4 G) (l : Zq G) :
    runX H qD P0 pk cmp (preShift P0.w l x) = runX H qD P0 pk cmp x := by
  unfold runX
  rw [hpk (preShift P0.w l x) x (X1_pre _ _ _) (Y1_pre _ _ _)]
  refine (run_x H qD { P0 with x := x } hrj (preShift P0.w l x)
    (X1_pre _ _ _).symm (Y1_pre _ _ _).symm _ _ ?_).symm
  intro c _
  simp only [hu2, csCheck_valid]
  have h1 := X1_pre P0.w l x
  have h2 := Y1_pre P0.w l x
  simp only [X1, Y1] at h1 h2
  rw [h1, h2]

open Classical in
include hrj hpk in
theorem bad_real (hG : (Fintype.card G).Prime) (hu2 : P0.u2 = pw P0.u1 P0.w) :
    Fintype.card (Zq G) *
      (univ.filter (fun x : X4 G => ∃ e ∈ (runX H qD P0 pk cmp x).2.2, acc H P0.k x e.2)).card
      ≤ qD * Fintype.card (X4 G) := by
  have key := line_count (fun l x => preShift P0.w l x) (fun l => preShift_inj P0.w l)
    (fun x : X4 G => ∃ e ∈ (runX H qD P0 pk cmp x).2.2, acc H P0.k x e.2) qD ?_
  · exact key
  intro x
  have hset : (univ.filter (fun l => ∃ e ∈ (runX H qD P0 pk cmp (preShift P0.w l x)).2.2,
      acc H P0.k (preShift P0.w l x) e.2)) = univ.filter (fun l =>
        ∃ e ∈ (runX H qD P0 pk cmp x).2.2, acc H P0.k (preShift P0.w l x) e.2) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      runX_pre_real H qD P0 hrj pk cmp hpk hu2]
  rw [hset]
  obtain ⟨g1, g2, g3⟩ := good_runX H qD P0 pk cmp x
  have hu : ∀ e ∈ (runX H qD P0 pk cmp x).2.2, ∀ l1 l2 : Zq G,
      acc H P0.k (preShift P0.w l1 x) e.2 → acc H P0.k (preShift P0.w l2 x) e.2 → l1 = l2 :=
    fun e he l1 l2 h1 h2 => uniq_pre H P0 hG x e.2 (g3 e he) l1 l2 h1 h2
  have hc := card_exists_le' (fun (l : Zq G) (e : Bool × CT G) =>
    acc H P0.k (preShift P0.w l x) e.2) _ hu
  exact hc.trans (g1.trans g2)

end Generic

end CityCS


namespace CityCS

open Finset

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) {HK : Type} [Fintype HK]
  (H : HK → G × G × G → Zq G) (qD : ℕ)

lemma pw_g_lin (a w b : Zq G) : pw g a * pw (pw g w) b = pw g (a + w * b) := by
  rw [← pw_mul, ← pw_add]

/-- public key with exponents `(w, x, θ)` and hash key `k`. -/
def pkOf (w : Zq G) (x : X4 G) (θ : Zq G) (k : HK) : (CS g HK H).PK :=
  (pw g w, pw g x.1 * pw (pw g w) x.2.1, pw g x.2.2.1 * pw (pw g w) x.2.2.2, pw g θ, k)

lemma pkOf_eq (w θ : Zq G) (k : HK) (x x' : X4 G) (hX : X1 w x = X1 w x')
    (hY : Y1 w x = Y1 w x') : pkOf g H w x θ k = pkOf g H w x' θ k := by
  simp only [pkOf, pw_g_lin]
  simp only [X1, Y1] at hX hY
  rw [hX, hY]

def Dθ (θ : Zq G) : G → G → G → G := fun a1 _ e => e * (pw a1 θ)⁻¹

/-- real-world (DDH tuple) reject-mode parameters. -/
def PR (k : HK) (w θ r : Zq G) (b : Bool) (x : X4 G) : Prm G HK :=
  { k := k, w := w, x := x, u1 := pw g r, u2 := pw (pw g r) w,
    E := fun m => pw (pw g r) θ * m, D := Dθ θ, rj := true, b := b }

/-- the real CS game is the full-mode proof oracle. -/
lemma cca_step (k : HK) (w z r : Zq G) (b : Bool) (x : X4 G) (s : Option (CT G) × ℕ)
    (L : List (Bool × CT G)) (q : CSQ G) :
    (ccaO (CS g HK H) qD (pkOf g H w x z k) ((x.1, x.2.1, x.2.2.1, x.2.2.2, z), k) r b s q).1 =
      (PO H qD { PR g k w z r b x with rj := false } (s, L) q).1 ∧
    (ccaO (CS g HK H) qD (pkOf g H w x z k) ((x.1, x.2.1, x.2.2.1, x.2.2.2, z), k) r b s q).2 =
      (PO H qD { PR g k w z r b x with rj := false } (s, L) q).2.1 := by
  obtain ⟨ch, v⟩ := s
  have hu2 : pw (pw g w) r = pw (pw g r) w := pw_comm g w r
  have he : pw (pw g z) r = pw (pw g r) z := pw_comm g z r
  have hv : ∀ α : Zq G, pw (pw g x.1 * pw (pw g w) x.2.1) r *
      pw (pw g x.2.2.1 * pw (pw g w) x.2.2.2) (r * α) =
      csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 α (pw g r) (pw (pw g r) w) := by
    intro α
    rw [csCheck_valid, pw_g_lin, pw_g_lin, ← pw_mul, ← pw_mul, ← pw_mul, ← pw_add]
    congr 1; ring
  rcases q with mm | c
  · rcases ch with _ | c0
    · simp only [ccaO, PO, PR, CS, pkOf, hu2, he, hv]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · simp only [ccaO, PO, PR]
    by_cases h1 : v < qD
    · by_cases h2 : ch = some c
      · simp [h1, h2]
      · by_cases h3 : c.2.1 = pw c.1 w
        · simp only [h1, h2, h3, if_true, if_false, acc, trip, Dθ]
          exact ⟨trivial, trivial⟩
        · simp only [h1, h2, h3, if_true, if_false, acc, trip, Dθ, Bool.false_eq_true]
          exact ⟨rfl, trivial⟩
    · simp [h1]

lemma cca_eq (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) (b : Bool) (ω : A.Ω)
    (k : HK) (w z r : Zq G) (x : X4 G) :
    ccaOut (CS g HK H) qD A b (ω, (w, (x.1, x.2.1, x.2.2.1, x.2.2.2, z), k), r) =
      ((A.comp ω (pkOf g H w x z k)).run (PO H qD { PR g k w z r b x with rj := false })
        ((none, 0), [])).1 := by
  unfold ccaOut
  have := run_rel (ccaO (CS g HK H) qD (pkOf g H w x z k) ((x.1, x.2.1, x.2.2.1, x.2.2.2, z), k) r b)
    (PO H qD { PR g k w z r b x with rj := false }) (fun s s' => s = s'.1)
    (fun s s' q hs => by
      obtain ⟨s1, L⟩ := s'
      simp only at hs; subst hs
      exact cca_step g H qD k w z r b x s L q)
    (A.comp ω (pkOf g H w x z k)) (none, 0) ((none, 0), []) rfl
  exact this.1


/-- parameters of the DDH reduction's simulation (full mode when `rj = false`). -/
def PD (k : HK) (w : Zq G) (x : X4 G) (z1 z2 r : Zq G) (u2 : G) (b : Bool) (rj : Bool) :
    Prm G HK :=
  { k := k, w := w, x := x, u1 := pw g r, u2 := u2,
    E := fun m => pw (pw g r) z1 * pw u2 z2 * m,
    D := fun a1 a2 e => e * (pw a1 z1 * pw a2 z2)⁻¹, rj := rj, b := b }

lemma ddh_step (k : HK) (w : Zq G) (x : X4 G) (z1 z2 r : Zq G) (u2 : G) (b : Bool)
    (s : Option (CT G) × ℕ) (L : List (Bool × CT G)) (q : CSQ G) :
    (ddhO HK H qD k x z1 z2 (pw g r) u2 b s q).1 = (PO H qD (PD g k w x z1 z2 r u2 b false) (s, L) q).1 ∧
    (ddhO HK H qD k x z1 z2 (pw g r) u2 b s q).2 = (PO H qD (PD g k w x z1 z2 r u2 b false) (s, L) q).2.1 := by
  obtain ⟨ch, v⟩ := s
  rcases q with mm | c
  · rcases ch with _ | c0
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · simp only [ddhO, PO, PD]
    by_cases h1 : v < qD
    · by_cases h2 : ch = some c
      · simp [h1, h2]
      · by_cases h3 : c.2.1 = pw c.1 w
        · simp only [h1, h2, h3, if_true, if_false, acc, trip]
          exact ⟨trivial, trivial⟩
        · simp only [h1, h2, h3, if_true, if_false, acc, trip, Bool.false_eq_true]
          exact ⟨rfl, trivial⟩
    · simp [h1]

lemma ddh_eq (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) (b : Bool) (ω : A.Ω) (k : HK)
    (w : Zq G) (x : X4 G) (z1 z2 r : Zq G) (u2 : G) :
    ddhSimOut g HK H qD A (ω, x, z1, z2, k) b (pw g w) (pw g r) u2 =
      ((A.comp ω (pkOf g H w x (z1 + w * z2) k)).run (PO H qD (PD g k w x z1 z2 r u2 b false))
        ((none, 0), [])).1 := by
  unfold ddhSimOut
  have hpk : ((pw g w, pw g x.1 * pw (pw g w) x.2.1, pw g x.2.2.1 * pw (pw g w) x.2.2.2,
      pw g z1 * pw (pw g w) z2, k) : (CS g HK H).PK) = pkOf g H w x (z1 + w * z2) k := by
    simp only [pkOf, pw_g_lin]
  simp only
  rw [hpk]
  exact (run_rel (ddhO HK H qD k x z1 z2 (pw g r) u2 b) (PO H qD (PD g k w x z1 z2 r u2 b false))
    (fun s s' => s = s'.1)
    (fun s s' q hs => by
      obtain ⟨s1, L⟩ := s'
      simp only at hs; subst hs
      exact ddh_step g H qD k w x z1 z2 r u2 b s L q)
    _ (none, 0) ((none, 0), []) rfl).1

/-- in the real world the reject-mode DDH simulation is the canonical reject oracle. -/
lemma PO_PD_real (k : HK) (w : Zq G) (x : X4 G) (z1 z2 r : Zq G) (b : Bool) :
    PO H qD (PD g k w x z1 z2 r (pw g (w * r)) b true) =
      PO H qD (PR g k w (z1 + w * z2) r b x) := by
  have hu2 : pw g (w * r) = pw (pw g r) w := by rw [mul_comm, pw_mul]
  have hE : (fun m => pw (pw g r) z1 * pw (pw g (w * r)) z2 * m) =
      fun m => pw (pw g r) (z1 + w * z2) * m := by
    funext m; rw [hu2, pw_add, pw_mul (pw g r) w z2]
  have : PD g k w x z1 z2 r (pw g (w * r)) b true =
      { PR g k w (z1 + w * z2) r b x with D := fun a1 a2 e => e * (pw a1 z1 * pw a2 z2)⁻¹ } := by
    simp only [PD, PR, hu2]
    rw [show (fun m => pw (pw g r) z1 * pw (pw (pw g r) w) z2 * m) =
        fun m => pw (pw g r) (z1 + w * z2) * m by rw [← hu2]; exact hE]
  rw [this]
  apply PO_D
  · rfl
  · intro a e
    simp only [PR, Dθ]
    rw [pw_add, pw_mul a w z2]

end CityCS


namespace CityCS

open Finset

lemma prob_dummy {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (E : X → Prop) :
    prob (fun p : X × Y => E p.1) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card]
  have : (univ.filter (fun p : X × Y => E p.1)) = (univ.filter E) ×ˢ (univ : Finset Y) := by
    ext p; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma card_zq {G : Type} [Fintype G] [Nonempty G] : Fintype.card (Zq G) = Fintype.card G :=
  ZMod.card _

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) {HK : Type} [Fintype HK]
  (H : HK → G × G × G → Zq G) (qD : ℕ) (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool)

/-- real-world coins `(ω, w, θ, k, r)`. -/
abbrev OR (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) := A.Ω × Zq G × Zq G × HK × Zq G

def P0R (b : Bool) (o : OR g H A) : Prm G HK := PR g o.2.2.2.1 o.2.1 o.2.2.1 o.2.2.2.2 b 0

def pkR (o : OR g H A) : X4 G → (CS g HK H).PK := fun x => pkOf g H o.2.1 x o.2.2.1 o.2.2.2.1

lemma pkR_hpk (o : OR g H A) : ∀ x x', X1 (P0R g H A false o).w x = X1 (P0R g H A false o).w x' →
    Y1 (P0R g H A false o).w x = Y1 (P0R g H A false o).w x' → pkR g H A o x = pkR g H A o x' :=
  fun x x' hX hY => pkOf_eq g H _ _ _ x x' hX hY

/-- the real-world bad event: some invalid query is accepted. -/
def BdR (b : Bool) (o : OR g H A) (x : X4 G) : Prop :=
  ∃ e ∈ (runX H qD (P0R g H A b o) (pkR g H A o) (A.comp o.1) x).2.2, acc H o.2.2.2.1 x e.2

def FR (b : Bool) (o : OR g H A) (x : X4 G) : Prop :=
  (runX H qD (P0R g H A b o) (pkR g H A o) (A.comp o.1) x).1 = true

lemma prob_BdR (hG : (Fintype.card G).Prime) (b : Bool) :
    prob (fun p : OR g H A × X4 G => BdR g H qD A b p.1 p.2) ≤ qD / Fintype.card G := by
  have h := prob_line (F := Zq G) (fun o x => BdR g H qD A b o x) qD Fintype.card_pos
    (fun o _ => by
      classical
      have := bad_real H qD (P0R g H A b o) rfl (pkR g H A o) (A.comp o.1)
        (fun x x' hX hY => pkOf_eq g H _ _ _ x x' hX hY) hG rfl
      convert this
      exact Iff.rfl)
  rw [card_zq] at h
  exact h

lemma full_R (b : Bool) (o : OR g H A) (x : X4 G) (h : ¬ BdR g H qD A b o x) :
    ((A.comp o.1 (pkOf g H o.2.1 x o.2.2.1 o.2.2.2.1)).run
      (PO H qD { PR g o.2.2.2.1 o.2.1 o.2.2.1 o.2.2.2.2 b x with rj := false })
      ((none, 0), [])).1 = true ↔ FR g H qD A b o x := by
  have := run_agree H qD (PR g o.2.2.2.1 o.2.1 o.2.2.1 o.2.2.2.2 b x) rfl
    (A.comp o.1 (pkOf g H o.2.1 x o.2.2.1 o.2.2.2.1)) ((none, 0), [])
    (fun e he hacc => h ⟨e, he, hacc⟩)
  unfold FR runX
  rw [this]
  rfl

lemma full_D (b : Bool) (o : OR g H A) (x : X4 G) (z2 : Zq G) (h : ¬ BdR g H qD A b o x) :
    ddhSimOut g HK H qD A (o.1, x, o.2.2.1 - o.2.1 * z2, z2, o.2.2.2.1) b (pw g o.2.1)
      (pw g o.2.2.2.2) (pw g (o.2.1 * o.2.2.2.2)) = true ↔ FR g H qD A b o x := by
  rw [ddh_eq]
  have hθ : o.2.2.1 - o.2.1 * z2 + o.2.1 * z2 = o.2.2.1 := sub_add_cancel _ _
  have hPO := PO_PD_real g H qD o.2.2.2.1 o.2.1 x (o.2.2.1 - o.2.1 * z2) z2 o.2.2.2.2 b
  rw [hθ] at hPO
  have hrun := run_agree H qD (PD g o.2.2.2.1 o.2.1 x (o.2.2.1 - o.2.1 * z2) z2 o.2.2.2.2
    (pw g (o.2.1 * o.2.2.2.2)) b true) rfl
    (A.comp o.1 (pkOf g H o.2.1 x o.2.2.1 o.2.2.2.1)) ((none, 0), [])
    (fun e he hacc => h ⟨e, (show e ∈ ((A.comp o.1 (pkOf g H o.2.1 x o.2.2.1 o.2.2.2.1)).run
      (PO H qD (PR g o.2.2.2.1 o.2.1 o.2.2.1 o.2.2.2.2 b x)) ((none, 0), [])).2.2 by
        rw [← hPO]; exact he), hacc⟩)
  rw [hθ]
  unfold FR runX
  have e2 : PD g o.2.2.2.1 o.2.1 x (o.2.2.1 - o.2.1 * z2) z2 o.2.2.2.2 (pw g (o.2.1 * o.2.2.2.2))
      b false = { PD g o.2.2.2.1 o.2.1 x (o.2.2.1 - o.2.1 * z2) z2 o.2.2.2.2
        (pw g (o.2.1 * o.2.2.2.2)) b true with rj := false } := rfl
  rw [e2, hrun, hPO]
  rfl


theorem cs_real_sim' (hG : (Fintype.card G).Prime) (b : Bool) :
    |prob (fun w => ccaOut (CS g HK H) qD A b w = true) -
      prob (fun p : (A.Ω × X4 G × Zq G × Zq G × HK) × Zq G × Zq G =>
        ddhSimOut g HK H qD A p.1 b (pw g p.2.1) (pw g p.2.2) (pw g (p.2.1 * p.2.2)) = true)|
      ≤ 2 * qD / Fintype.card G := by
  let e0 : OR g H A × X4 G ≃ A.Ω × (CS g HK H).KC × (CS g HK H).RC :=
    { toFun := fun p => (p.1.1, (p.1.2.1, (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1.2.2.1),
        p.1.2.2.2.1), p.1.2.2.2.2)
      invFun := fun q => ((q.1, q.2.1.1, q.2.1.2.1.2.2.2.2, q.2.1.2.2, q.2.2),
        (q.2.1.2.1.1, q.2.1.2.1.2.1, q.2.1.2.1.2.2.1, q.2.1.2.1.2.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e1 : (OR g H A × X4 G) × Zq G ≃ (A.Ω × X4 G × Zq G × Zq G × HK) × Zq G × Zq G :=
    { toFun := fun q => ((q.1.1.1, q.1.2, q.1.1.2.2.1 - q.1.1.2.1 * q.2, q.2, q.1.1.2.2.2.1),
        q.1.1.2.1, q.1.1.2.2.2.2)
      invFun := fun p => (((p.1.1, p.2.1, p.1.2.2.1 + p.2.1 * p.1.2.2.2.1, p.1.2.2.2.2, p.2.2),
        p.1.2.1), p.1.2.2.2.1)
      left_inv := fun q => by
        obtain ⟨⟨⟨ω, w, θ, k, r⟩, x⟩, z2⟩ := q
        simp
      right_inv := fun p => by
        obtain ⟨⟨ω, x, z1, z2, k⟩, w, r⟩ := p
        simp }
  have h1 : prob (fun w => ccaOut (CS g HK H) qD A b w = true) =
      prob (fun p : OR g H A × X4 G => ((A.comp p.1.1 (pkOf g H p.1.2.1 p.2 p.1.2.2.1 p.1.2.2.2.1)).run
        (PO H qD { PR g p.1.2.2.2.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 b p.2 with rj := false })
        ((none, 0), [])).1 = true) := by
    refine Eq.trans (prob_equiv e0 _).symm ?_
    unfold prob
    congr 4
    funext p
    obtain ⟨⟨ω, w, θ, k, r⟩, x⟩ := p
    exact congrArg (fun y => y = true) (cca_eq g H qD A b ω k w θ r x)
  have h2 : prob (fun p : (A.Ω × X4 G × Zq G × Zq G × HK) × Zq G × Zq G =>
        ddhSimOut g HK H qD A p.1 b (pw g p.2.1) (pw g p.2.2) (pw g (p.2.1 * p.2.2)) = true) =
      prob (fun q : (OR g H A × X4 G) × Zq G => ddhSimOut g HK H qD A
        (q.1.1.1, q.1.2, q.1.1.2.2.1 - q.1.1.2.1 * q.2, q.2, q.1.1.2.2.2.1) b (pw g q.1.1.2.1)
        (pw g q.1.1.2.2.2.2) (pw g (q.1.1.2.1 * q.1.1.2.2.2.2)) = true) :=
    (prob_equiv e1 _).symm
  have h3 := abs_prob_sub_le _ (fun p : OR g H A × X4 G => FR g H qD A b p.1 p.2)
    (fun p : OR g H A × X4 G => BdR g H qD A b p.1 p.2)
    (fun p hp => by
      by_cases hb : BdR g H qD A b p.1 p.2
      · exact Or.inr hb
      · exact Or.inl ((full_R g H qD A b p.1 p.2 hb).1 hp))
    (fun p hp => by
      by_cases hb : BdR g H qD A b p.1 p.2
      · exact Or.inr hb
      · exact Or.inl ((full_R g H qD A b p.1 p.2 hb).2 hp))
  have h4 := abs_prob_sub_le _ (fun q : (OR g H A × X4 G) × Zq G => FR g H qD A b q.1.1 q.1.2)
    (fun q : (OR g H A × X4 G) × Zq G => BdR g H qD A b q.1.1 q.1.2)
    (fun q hq => by
      by_cases hb : BdR g H qD A b q.1.1 q.1.2
      · exact Or.inr hb
      · exact Or.inl ((full_D g H qD A b q.1.1 q.1.2 q.2 hb).1 hq))
    (fun q hq => by
      by_cases hb : BdR g H qD A b q.1.1 q.1.2
      · exact Or.inr hb
      · exact Or.inl ((full_D g H qD A b q.1.1 q.1.2 q.2 hb).2 hq))
  rw [prob_dummy (fun p : OR g H A × X4 G => FR g H qD A b p.1 p.2),
    prob_dummy (fun p : OR g H A × X4 G => BdR g H qD A b p.1 p.2)] at h4
  have h5 := prob_BdR g H qD A hG b
  rw [h1, h2]
  have := abs_sub_le (prob (fun p : OR g H A × X4 G => ((A.comp p.1.1 (pkOf g H p.1.2.1 p.2 p.1.2.2.1 p.1.2.2.2.1)).run
        (PO H qD { PR g p.1.2.2.2.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 b p.2 with rj := false })
        ((none, 0), [])).1 = true)) (prob (fun p : OR g H A × X4 G => FR g H qD A b p.1 p.2))
    (prob (fun q : (OR g H A × X4 G) × Zq G => ddhSimOut g HK H qD A
        (q.1.1.1, q.1.2, q.1.1.2.2.1 - q.1.1.2.1 * q.2, q.2, q.1.1.2.2.2.1) b (pw g q.1.1.2.1)
        (pw g q.1.1.2.2.2.2) (pw g (q.1.1.2.1 * q.1.1.2.2.2.2)) = true))
  rw [abs_sub_comm (prob (fun p : OR g H A × X4 G => FR g H qD A b p.1 p.2))] at this
  have h6 : (2 * qD / Fintype.card G : ℝ) = 2 * (qD / Fintype.card G) := by ring
  rw [h6]
  linarith

end CityCS

open CityCS in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) (HK : Type)
    [Fintype HK] (H : HK → G × G × G → Zq G) (qD : ℕ)
    (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) (hG : (Fintype.card G).Prime) (b : Bool) :
    |prob (fun w => ccaOut (CS g HK H) qD A b w = true) -
      prob (fun p : (A.Ω × (Zq G × Zq G × Zq G × Zq G) × Zq G × Zq G × HK) × Zq G × Zq G =>
        ddhSimOut g HK H qD A p.1 b (pw g p.2.1) (pw g p.2.2) (pw g (p.2.1 * p.2.2)) = true)|
      ≤ 2 * qD / Fintype.card G :=
  CityCS.cs_real_sim' g H qD A hG b
