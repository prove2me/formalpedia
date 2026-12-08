-- Prove2me | solution 1 for PRUMicrocrypt.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:47:02.210684+00:00
-- url     : https://prove2.me/submissions/5ee7d8c0-3736-4332-bc0b-1c6eaa59fe3f

import Mathlib
import Definitions.hex_b5.hex_80.Def_PRUMicrocrypt_sensitivity

set_option autoImplicit false

noncomputable section
namespace PRUMicrocrypt
namespace L66

/-! ### Uniform averages -/

lemma avg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    unifAvg f ≤ unifAvg g := by
  unfold unifAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.2 (Nat.cast_nonneg _))

lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) : unifAvg (fun _ : α => c) = c := by
  unfold unifAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    unifAvg f = unifAvg (fun a => unifAvg (fun b => f (a, b))) := by
  unfold unifAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.mul_sum, Nat.cast_mul, mul_inv]
  ring

lemma avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    unifAvg (fun a => unifAvg (fun b => f a b)) = unifAvg (fun b => unifAvg (fun a => f a b)) := by
  unfold unifAvg
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  ring

lemma avg_sub_const {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ) :
    unifAvg (fun x => f x - c) = unifAvg f - c := by
  unfold unifAvg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

lemma avg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ unifAvg f := by
  unfold unifAvg
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => h x)

lemma avg_indicator {α : Type*} [Fintype α] (E : α → Prop) [DecidablePred E] :
    unifAvg (fun x => if E x then (1 : ℝ) else 0) = unifProb E := by
  classical
  unfold unifAvg unifProb
  rw [Finset.sum_boole, div_eq_inv_mul]
  congr 2
  congr 1
  ext x; simp

lemma prob_le_avg {α : Type*} [Fintype α] (E : α → Prop) [DecidablePred E] (f : α → ℝ)
    (h : ∀ x, (if E x then (1 : ℝ) else 0) ≤ f x) : unifProb E ≤ unifAvg f := by
  classical
  rw [← avg_indicator]
  exact avg_mono (fun x => by convert h x)

/-- `E_T[F(T k)] = E_S[F S]` -/
lemma avg_coord {K : ℕ} {Row : Type*} [Fintype Row] (k : Fin K) (F : Row → ℝ) :
    unifAvg (fun T : Fin K → Row => F (T k)) = unifAvg F := by
  classical
  let e := Equiv.piSplitAt k (fun _ : Fin K => Row)
  unfold unifAvg
  have hs : ∑ T : Fin K → Row, F (T k) = ∑ p : Row × ({j // j ≠ k} → Row), F p.1 := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp [e, Equiv.piSplitAt]
  have hc : Fintype.card (Fin K → Row) = Fintype.card (Row × ({j // j ≠ k} → Row)) :=
    Fintype.card_congr e
  rw [hs, hc, Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  by_cases h0 : Fintype.card ({j // j ≠ k} → Row) = 0
  · have : IsEmpty ({j // j ≠ k} → Row) := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Row := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨x⟩ := hne
      exact (‹IsEmpty ({j // j ≠ k} → Row)›).false (fun _ => x)
    simp [Finset.univ_eq_empty]
  · rw [Nat.cast_mul, mul_inv]
    field_simp

/-! ### The argument for one `z` -/

variable {K : ℕ} {Row : Type*} [Fintype Row] [DecidableEq Row] [Nonempty Row]

def phi (a u : ℝ) : ℝ := max (u - a) 0

def hh (r : (Fin K → Row) → ℝ) (S₀ S₁ : Fin K → Row) (s : Fin K → Bool) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    |r (fun j => if s j then S₁ j else S₀ j) - r (fun j => if flipBit s k j then S₁ j else S₀ j)|

def hp (r : (Fin K → Row) → ℝ) (R T : Fin K → Row) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, |r R - r (Function.update R k (T k))|

def eqv (s : Fin K → Bool) : (Fin K → Row) × (Fin K → Row) ≃ (Fin K → Row) × (Fin K → Row) where
  toFun p := (fun j => if s j then p.2 j else p.1 j, fun j => if s j then p.1 j else p.2 j)
  invFun q := (fun j => if s j then q.2 j else q.1 j, fun j => if s j then q.1 j else q.2 j)
  left_inv p := by
    ext j <;> simp only <;> split_ifs <;> rfl
  right_inv q := by
    ext j <;> simp only <;> split_ifs <;> rfl

lemma hh_eqv (r : (Fin K → Row) → ℝ) (s : Fin K → Bool) (R T : Fin K → Row) :
    hh r (eqv s (R, T)).1 (eqv s (R, T)).2 s = hp r R T := by
  unfold hh hp
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have e1 : (fun j => if s j then (eqv s (R, T)).2 j else (eqv s (R, T)).1 j) = R := by
    funext j; simp only [eqv, Equiv.coe_fn_mk]; split_ifs <;> rfl
  have e2 : (fun j => if flipBit s k j then (eqv s (R, T)).2 j else (eqv s (R, T)).1 j) =
      Function.update R k (T k) := by
    funext j
    simp only [eqv, Equiv.coe_fn_mk, flipBit]
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      cases s j <;> simp
    · simp only [Function.update_of_ne hj]
      split_ifs <;> rfl
  rw [e1, e2]

lemma hh_le_one (r : (Fin K → Row) → ℝ) (hr : ∀ R, 0 ≤ r R ∧ r R ≤ 1)
    (S₀ S₁ : Fin K → Row) (s : Fin K → Bool) : hh r S₀ S₁ s ≤ 1 := by
  unfold hh
  have hb : ∀ k : Fin K, |r (fun j => if s j then S₁ j else S₀ j) -
      r (fun j => if flipBit s k j then S₁ j else S₀ j)| ≤ 1 := by
    intro k
    have h1 := hr (fun j => if s j then S₁ j else S₀ j)
    have h2 := hr (fun j => if flipBit s k j then S₁ j else S₀ j)
    rw [abs_le]; constructor <;> linarith
  by_cases hK : K = 0
  · subst hK; simp
  · have hK' : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
    calc (1 / (K : ℝ)) * _ ≤ (1 / (K : ℝ)) * ∑ _k : Fin K, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hb k) (by positivity)
      _ = 1 := by simp; field_simp

lemma step_hyp (r : (Fin K → Row) → ℝ) (hr : ∀ R, 0 ≤ r R ∧ r R ≤ 1) (a qbad : ℝ) (ha : 0 ≤ a)
    (hyp : ∀ S₀ S₁ : Fin K → Row,
      unifProb (fun s : Fin K → Bool =>
        a < (1 / (K : ℝ)) * ∑ k : Fin K,
          |r (fun j => if s j then S₁ j else S₀ j) -
            r (fun j => if flipBit s k j then S₁ j else S₀ j)|) ≤ qbad) :
    unifAvg (fun p : (Fin K → Row) × (Fin K → Row) => phi a (hp r p.1 p.2)) ≤ qbad := by
  classical
  -- constant in `s`
  have h1 : unifAvg (fun p : (Fin K → Row) × (Fin K → Row) => phi a (hp r p.1 p.2)) =
      unifAvg (fun s : Fin K → Bool =>
        unifAvg (fun p : (Fin K → Row) × (Fin K → Row) => phi a (hh r p.1 p.2 s))) := by
    rw [← avg_const (α := Fin K → Bool)
      (unifAvg (fun p : (Fin K → Row) × (Fin K → Row) => phi a (hp r p.1 p.2)))]
    congr 1; funext s
    unfold unifAvg
    congr 1
    rw [← Equiv.sum_comp (eqv s) (fun q => phi a (hh r q.1 q.2 s))]
    exact Finset.sum_congr rfl (fun p _ => by rw [hh_eqv])
  rw [h1, avg_comm]
  have h2 : ∀ p : (Fin K → Row) × (Fin K → Row),
      unifAvg (fun s : Fin K → Bool => phi a (hh r p.1 p.2 s)) ≤ qbad := by
    intro p
    refine le_trans ?_ (hyp p.1 p.2)
    rw [← avg_indicator]
    apply avg_mono
    intro s
    have hle := hh_le_one r hr p.1 p.2 s
    unfold phi
    change max (hh r p.1 p.2 s - a) 0 ≤ if a < hh r p.1 p.2 s then 1 else 0
    split_ifs with h
    · exact max_le (by linarith) zero_le_one
    · exact le_of_eq (max_eq_right (by linarith))
  calc _ ≤ unifAvg (fun _ : (Fin K → Row) × (Fin K → Row) => qbad) := avg_mono h2
    _ = qbad := avg_const qbad

def gfun (r : (Fin K → Row) → ℝ) (R : Fin K → Row) : ℝ :=
  unifAvg (fun p : Fin K × Row => |r R - r (Function.update R p.1 p.2)|)

lemma g_eq (hK : 1 ≤ K) (r : (Fin K → Row) → ℝ) (R : Fin K → Row) :
    unifAvg (fun T : Fin K → Row => hp r R T) = gfun r R := by
  unfold gfun hp
  rw [avg_prod]
  have : ∀ T : Fin K → Row, (1 / (K : ℝ)) * ∑ k : Fin K, |r R - r (Function.update R k (T k))| =
      unifAvg (fun k : Fin K => |r R - r (Function.update R k (T k))|) := by
    intro T; unfold unifAvg; simp
  simp only [this]
  rw [avg_comm]
  congr 1; funext k
  exact avg_coord k (fun S => |r R - r (Function.update R k S)|)

lemma jensen {α : Type*} [Fintype α] [Nonempty α] (a : ℝ) (f : α → ℝ) :
    phi a (unifAvg f) ≤ unifAvg (fun x => phi a (f x)) := by
  unfold phi
  apply max_le
  · rw [← avg_sub_const]
    exact avg_mono (fun x => le_max_left _ _)
  · exact avg_nonneg (fun x => le_max_right _ _)

lemma one_z (hK : 1 ≤ K) (r : (Fin K → Row) → ℝ) (hr : ∀ R, 0 ≤ r R ∧ r R ≤ 1) (a qbad : ℝ)
    (ha : 0 ≤ a)
    (hyp : ∀ S₀ S₁ : Fin K → Row,
      unifProb (fun s : Fin K → Bool =>
        a < (1 / (K : ℝ)) * ∑ k : Fin K,
          |r (fun j => if s j then S₁ j else S₀ j) -
            r (fun j => if flipBit s k j then S₁ j else S₀ j)|) ≤ qbad)
    (b : ℝ) (hb : 0 < b) :
    unifProb (fun R : Fin K → Row => a + b < gfun r R) ≤ qbad / b := by
  classical
  have hE : unifAvg (fun R => phi a (gfun r R)) ≤ qbad := by
    calc unifAvg (fun R => phi a (gfun r R))
        ≤ unifAvg (fun R => unifAvg (fun T : Fin K → Row => phi a (hp r R T))) := by
          apply avg_mono; intro R; rw [← g_eq hK]; exact jensen a _
      _ = unifAvg (fun p : (Fin K → Row) × (Fin K → Row) => phi a (hp r p.1 p.2)) :=
          (avg_prod (fun p : (Fin K → Row) × (Fin K → Row) => phi a (hp r p.1 p.2))).symm
      _ ≤ qbad := step_hyp r hr a qbad ha hyp
  have hM : unifProb (fun R : Fin K → Row => a + b < gfun r R) ≤
      unifAvg (fun R => phi a (gfun r R) / b) := by
    apply prob_le_avg
    intro R
    split_ifs with h
    · rw [le_div_iff₀ hb, one_mul]; unfold phi; exact le_trans (by linarith) (le_max_left _ _)
    · exact div_nonneg (le_max_right _ _) hb.le
  have : unifAvg (fun R => phi a (gfun r R) / b) = unifAvg (fun R => phi a (gfun r R)) / b := by
    unfold unifAvg; simp only; rw [← Finset.sum_div, mul_div_assoc]
  rw [this] at hM
  exact le_trans hM (div_le_div_of_nonneg_right hE hb.le)

lemma union_bound {α Z : Type*} [Fintype α] [Fintype Z] (E : Z → α → Prop) :
    unifProb (fun x => ∃ z, E z x) ≤ ∑ z, unifProb (E z) := by
  classical
  unfold unifProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h1 : (Finset.univ.filter (fun x => ∃ z, E z x)).card ≤
      (Finset.univ.biUnion (fun z => Finset.univ.filter (E z))).card :=
    Finset.card_le_card (by intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hx ⊢; obtain ⟨z, hz⟩ := hx; exact ⟨z, hz⟩)
  have h2 := le_trans h1 Finset.card_biUnion_le
  have h3 : ((Finset.univ.filter (fun x => ∃ z, E z x)).card : ℝ) ≤
      ∑ z, ((Finset.univ.filter (E z)).card : ℝ) := by exact_mod_cast h2
  convert h3 using 2 <;> first | rfl | (congr 1; ext x; simp)

end L66
end PRUMicrocrypt
end

open PRUMicrocrypt in
theorem solution (K : ℕ) (hK : 1 ≤ K) {Row Z : Type*} [Fintype Row] [DecidableEq Row]
    [Nonempty Row] [Fintype Z]
    (r : Z → (Fin K → Row) → ℝ) (hr : ∀ z R, 0 ≤ r z R ∧ r z R ≤ 1)
    (a qbad : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ qbad)
    (hyp : ∀ (S₀ S₁ : Fin K → Row) (z : Z),
      unifProb (fun s : Fin K → Bool =>
        a < (1 / (K : ℝ)) * ∑ k : Fin K,
          |r z (fun j => if s j then S₁ j else S₀ j) -
            r z (fun j => if flipBit s k j then S₁ j else S₀ j)|) ≤ qbad) :
    ∀ b : ℝ, 0 < b →
      unifProb (fun R : Fin K → Row => ∃ z : Z,
        a + b < unifAvg (fun p : Fin K × Row => |r z R - r z (Function.update R p.1 p.2)|)) ≤
        (Fintype.card Z : ℝ) * qbad / b := by
  intro b hb
  have _ := hq
  refine le_trans (L66.union_bound (fun z R => a + b <
    unifAvg (fun p : Fin K × Row => |r z R - r z (Function.update R p.1 p.2)|))) ?_
  calc ∑ z : Z, unifProb (fun R : Fin K → Row => a + b <
          unifAvg (fun p : Fin K × Row => |r z R - r z (Function.update R p.1 p.2)|))
      ≤ ∑ _z : Z, qbad / b := Finset.sum_le_sum (fun z _ =>
          L66.one_z hK (r z) (hr z) a qbad ha (fun S₀ S₁ => hyp S₀ S₁ z) b hb)
    _ = (Fintype.card Z : ℝ) * qbad / b := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
