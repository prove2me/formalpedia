-- Prove2me | solution 1 for CityOneMore.oprf_oblivious
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:45:46.483231+00:00
-- url     : https://prove2.me/submissions/cfded586-f112-410f-8f72-bf6ac41cf8d1

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

/-! ### from Basic -/
namespace CityOneMore.Sol

open Classical in
lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases (Fintype.card Ω).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  gcongr
  exact h _

lemma prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    prob (fun w : A × B => E w.1) = prob E := by
  classical
  unfold prob
  have hc : (Finset.univ.filter (fun w : A × B => E w.1)).card =
      (Finset.univ.filter E).card * Fintype.card B := by
    rw [← Finset.card_univ, ← Finset.card_product, ← Finset.filter_product_left,
      Finset.univ_product_univ]
  rw [hc, Fintype.card_prod]
  have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma prob_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  unfold prob; congr

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  congr 1; funext w; exact propext (h w)

open Classical in
/-- Independence lower bound on a product space. -/
lemma prob_prod_ge {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop)
    (F : A → B → Prop) (α : ℝ) (h : ∀ a, E a → α ≤ prob (F a)) :
    α * prob E ≤ prob (fun w : A × B => E w.1 ∧ F w.1 w.2) := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rcases (Fintype.card A).eq_zero_or_pos with hA | hA
  · simp [hA]
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  rw [Nat.cast_mul, mul_div_assoc', div_le_div_iff₀ hA' (by positivity), Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  by_cases hE : E a
  · have hb := h a hE
    rw [prob_eq_sum, le_div_iff₀ hB] at hb
    have : (∑ y, if F a y then (1 : ℝ) else 0) =
        ∑ y, if (E (a, y).1 ∧ F (a, y).1 (a, y).2) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun y _ => by simp [hE])
    have h2 : (α * 1) * ((Fintype.card A : ℝ) * Fintype.card B) ≤
        (∑ y, if F a y then (1 : ℝ) else 0) * Fintype.card A := by nlinarith
    calc _ = α * 1 * ((Fintype.card A : ℝ) * Fintype.card B) := by rw [if_pos hE]
      _ ≤ _ := h2
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl (fun y _ => by by_cases hF : F a y <;> simp [hE, hF])
  · simp [hE]

/-! ## OComp lemmas -/

lemma run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (k : α → OComp Q R β) (s : S) :
    (c.bind k).run O s = (k (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k' ih => exact ih _ _

end CityOneMore.Sol

/-! ### from Easy -/
namespace CityOneMore.Sol

theorem blind_rsa_correct' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (f : G ≃* G) (h r : G) :
    chaumUnblind (f.symm (chaumBlind f h r)) r = f.symm h ∧
      f (chaumUnblind (f.symm (chaumBlind f h r)) r) = h := by
  have h1 : chaumUnblind (f.symm (chaumBlind f h r)) r = f.symm h := by
    simp [chaumUnblind, chaumBlind, map_mul]
  exact ⟨h1, by rw [h1]; simp⟩

/-- A guess that is a function of data independent of the bit is right half of the time. -/
lemma prob_guess_half {A : Type*} [Fintype A] [Nonempty A] (g : A → Bool) :
    prob (fun w : A × Bool => g w.1 = w.2) = 1 / 2 := by
  classical
  rw [prob_eq_card_div]
  have hc : (Finset.univ.filter (fun w : A × Bool => g w.1 = w.2)).card = Fintype.card A := by
    rw [← Finset.card_univ]
    apply Finset.card_bij' (fun w _ => w.1) (fun a _ => (a, g a))
    · intro a _; simp
    · intro a _; simp
    · rintro ⟨a, b⟩ h; simp at h; simp [h]
    · intro a _; rfl
  rw [hc, Fintype.card_prod, Fintype.card_bool]
  have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

theorem blind_rsa_blind' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (f : G ≃* G) (h0 h1 : G) (S : Signer G) :
    prob (blindWins f h0 h1 S) = 1 / 2 := by
  classical
  -- the guess as a function of the signer's view
  let g : S.Ω × G × G → Bool := fun a =>
    S.guess a.1 a.2 (if f (S.sign a.1 a.2).1 = a.2.1 ∧ f (S.sign a.1 a.2).2 = a.2.2
      then some (f.symm h0, f.symm h1) else none)
  -- change of variables (ω, b, r0, r1) ↦ ((ω, z), b)
  let mulE : G → G ≃ G := fun c => f.toEquiv.trans (Equiv.mulLeft c)
  let e : S.Ω × Bool × G × G ≃ (S.Ω × G × G) × Bool :=
    { toFun := fun w => ((w.1, mulE (if w.2.1 then h1 else h0) w.2.2.1,
          mulE (if w.2.1 then h0 else h1) w.2.2.2), w.2.1)
      invFun := fun v => (v.1.1, v.2, (mulE (if v.2 then h1 else h0)).symm v.1.2.1,
          (mulE (if v.2 then h0 else h1)).symm v.1.2.2)
      left_inv := by rintro ⟨ω, b, r0, r1⟩; simp
      right_inv := by rintro ⟨⟨ω, z0, z1⟩, b⟩; simp }
  have key : ∀ w, blindWins f h0 h1 S w ↔ g (e w).1 = (e w).2 := by
    rintro ⟨ω, b, r0, r1⟩
    have hm : ∀ c r : G, mulE c r = c * f r := fun c r => rfl
    have hv : ∀ (s c r : G), f (chaumUnblind s r) = c ↔ f s = c * f r := by
      intro s c r
      simp only [chaumUnblind, map_mul, map_inv, mul_inv_eq_iff_eq_mul]
    have hu : ∀ (s c r : G), f s = c * f r → chaumUnblind s r = f.symm c := by
      intro s c r h
      rw [MulEquiv.eq_symm_apply]
      exact (hv s c r).2 h
    simp only [blindWins, g, e, Equiv.coe_fn_mk, chaumBlind, hm, hv]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      by_cases hc : f (S.sign ω (h0 * f r0, h1 * f r1)).1 = h0 * f r0 ∧
          f (S.sign ω (h0 * f r0, h1 * f r1)).2 = h1 * f r1
      · rw [if_pos hc, if_pos hc, hu _ _ _ hc.1, hu _ _ _ hc.2]
      · rw [if_neg hc, if_neg hc]
    · simp only [if_true]
      by_cases hc : f (S.sign ω (h1 * f r0, h0 * f r1)).1 = h1 * f r0 ∧
          f (S.sign ω (h1 * f r0, h0 * f r1)).2 = h0 * f r1
      · rw [if_pos hc, if_pos hc, hu _ _ _ hc.1, hu _ _ _ hc.2]
      · rw [if_neg hc, if_neg hc]
  rw [prob_congr key, prob_equiv e (fun v => g v.1 = v.2)]
  exact prob_guess_half g

lemma pow_val_mul_inv {G : Type} [CommGroup G] [Fintype G] (p : ℕ) [Fact p.Prime]
    (hG : Fintype.card G = p) (u : G) (r : (ZMod p)ˣ) :
    (u ^ (r : ZMod p).val) ^ ((r⁻¹ : (ZMod p)ˣ) : ZMod p).val = u := by
  rw [← pow_mul]
  have h1 : ((r : ZMod p).val * ((r⁻¹ : (ZMod p)ˣ) : ZMod p).val) % p = 1 := by
    have := ZMod.val_mul (r : ZMod p) ((r⁻¹ : (ZMod p)ˣ) : ZMod p)
    rw [← this, Units.mul_inv]
    exact ZMod.val_one p
  have hp : u ^ p = 1 := by rw [← hG]; exact pow_card_eq_one
  rw [← Nat.div_add_mod ((r : ZMod p).val * ((r⁻¹ : (ZMod p)ˣ) : ZMod p).val) p, h1,
    pow_add, pow_mul, hp, one_pow, one_mul, pow_one]

lemma pow_units_bij {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (p : ℕ)
    [Fact p.Prime] (hG : Fintype.card G = p) (h : G) (hh : h ≠ 1) :
    ∃ e : (ZMod p)ˣ ≃ {g : G // g ≠ 1}, ∀ r, (e r : G) = h ^ (r : ZMod p).val := by
  classical
  have hp : (Fact.out : p.Prime) = (Fact.out : p.Prime) := rfl
  have hord : orderOf h = p := by
    have := orderOf_dvd_card (x := h)
    rw [hG] at this
    rcases (Nat.dvd_prime Fact.out).1 this with h1 | h1
    · exact absurd (orderOf_eq_one_iff.1 h1) hh
    · exact h1
  let F : (ZMod p)ˣ → {g : G // g ≠ 1} := fun r => ⟨h ^ (r : ZMod p).val, by
    intro hc
    have := orderOf_dvd_of_pow_eq_one hc
    rw [hord] at this
    have hlt := ZMod.val_lt (r : ZMod p)
    have hz : (r : ZMod p).val = 0 := Nat.eq_zero_of_dvd_of_lt this hlt
    rw [ZMod.val_eq_zero] at hz
    exact r.ne_zero hz⟩
  have hinj : Function.Injective F := by
    intro a b hab
    have hab' : h ^ (a : ZMod p).val = h ^ (b : ZMod p).val := congrArg Subtype.val hab
    have := (pow_inj_mod (x := h)).1 hab'
    rw [hord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact Units.ext (ZMod.val_injective p this)
  have hcard : Fintype.card (ZMod p)ˣ = Fintype.card {g : G // g ≠ 1} := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, Fintype.card_subtype_compl,
      hG]
    simp
  have hbij : Function.Bijective F :=
    (Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, hcard⟩
  exact ⟨Equiv.ofBijective F hbij, fun r => rfl⟩

theorem oprf_oblivious' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (p : ℕ) [Fact p.Prime] (hG : Fintype.card G = p) (φ : G ≃* G) :
    (∀ (h : G) (r : (ZMod p)ˣ),
        φ (h ^ (r : ZMod p).val) ^ ((r⁻¹ : (ZMod p)ˣ) : ZMod p).val = φ h) ∧
      ∀ (h h' : G), h ≠ 1 → h' ≠ 1 → ∀ E : G → Prop,
        prob (fun r : (ZMod p)ˣ => E (h ^ (r : ZMod p).val)) =
          prob (fun r : (ZMod p)ˣ => E (h' ^ (r : ZMod p).val)) := by
  refine ⟨fun h r => ?_, fun h h' hh hh' E => ?_⟩
  · rw [map_pow]; exact pow_val_mul_inv p hG _ r
  · obtain ⟨e, he⟩ := pow_units_bij p hG h hh
    obtain ⟨e', he'⟩ := pow_units_bij p hG h' hh'
    have h1 := prob_equiv e (fun g : {g : G // g ≠ 1} => E g)
    have h2 := prob_equiv e' (fun g : {g : G // g ≠ 1} => E g)
    simp only [he] at h1
    simp only [he'] at h2
    rw [h1, h2]

end CityOneMore.Sol

open CityOneMore CityOneMore.Sol in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (p : ℕ) [Fact p.Prime] (hG : Fintype.card G = p) (φ : G ≃* G) :
    (∀ (h : G) (r : (ZMod p)ˣ),
        φ (h ^ (r : ZMod p).val) ^ ((r⁻¹ : (ZMod p)ˣ) : ZMod p).val = φ h) ∧
      ∀ (h h' : G), h ≠ 1 → h' ≠ 1 → ∀ E : G → Prop,
        prob (fun r : (ZMod p)ˣ => E (h ^ (r : ZMod p).val)) =
          prob (fun r : (ZMod p)ˣ => E (h' ^ (r : ZMod p).val)) :=
  oprf_oblivious' p hG φ
