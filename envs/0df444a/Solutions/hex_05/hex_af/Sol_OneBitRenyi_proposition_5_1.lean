-- Prove2me | solution 1 for OneBitRenyi.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:43:48.146414+00:00
-- url     : https://prove2.me/submissions/16ba9b4a-6ea7-4dff-8802-116b139ff7fe

import Mathlib
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

open OneBitRenyi

namespace P51

variable {d : ℕ}

/-- letters `(i, ε)` of the free group on `Fin d` -/
abbrev Ltr (d : ℕ) := Fin d × Bool

def iv (a : Ltr d) : Ltr d := (a.1, !a.2)

lemma iv_iv (a : Ltr d) : iv (iv a) = a := by simp [iv]

lemma iv_ne (a : Ltr d) : iv a ≠ a := by
  intro h; have := congrArg Prod.snd h; simp [iv] at this

lemma iv_injective : Function.Injective (iv (d := d)) := fun a b h => by
  rw [← iv_iv a, h, iv_iv]

def ltr (a : Ltr d) : FreeGroup (Fin d) := FreeGroup.mk [a]

lemma ltr_iv (a : Ltr d) : ltr (iv a) = (ltr a)⁻¹ := by
  simp [ltr, iv, FreeGroup.inv_mk, FreeGroup.invRev]

def cone (a : Ltr d) : Set (FreeGroup (Fin d)) := {g | g.toWord.head? = some a}

lemma cone_disj {a b : Ltr d} {g : FreeGroup (Fin d)} (ha : g ∈ cone a) (hb : g ∈ cone b) :
    a = b := by
  simp only [cone, Set.mem_setOf_eq] at ha hb
  rw [ha] at hb; exact Option.some_injective _ hb

lemma toWord_ltr_mul (a : Ltr d) (g : FreeGroup (Fin d)) :
    (ltr a * g).toWord = FreeGroup.reduce (a :: g.toWord) := by
  rw [ltr, FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  rfl

lemma toWord_ltr_mul_of_not {a : Ltr d} {g : FreeGroup (Fin d)}
    (h : g.toWord.head? ≠ some (iv a)) : (ltr a * g).toWord = a :: g.toWord := by
  rw [toWord_ltr_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  rcases hw : g.toWord with _ | ⟨hd, tl⟩
  · rfl
  · rw [hw] at h
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply h
    obtain ⟨i, e⟩ := hd
    obtain ⟨i', e'⟩ := a
    simp only at h1 h2
    subst h1 h2
    simp [iv]

lemma toWord_ltr_mul_of_eq {a : Ltr d} {g : FreeGroup (Fin d)} {tl : List (Ltr d)}
    (h : g.toWord = iv a :: tl) : (ltr a * g).toWord = tl := by
  rw [toWord_ltr_mul, FreeGroup.reduce.cons, FreeGroup.reduce_toWord, h]
  simp only
  rw [if_pos]
  simp [iv]

/-- ping-pong (2): no cancellation -/
lemma pp2 {a : Ltr d} {g : FreeGroup (Fin d)} (h : g ∉ cone (iv a)) : ltr a * g ∈ cone a := by
  simp only [cone, Set.mem_setOf_eq] at h ⊢
  rw [toWord_ltr_mul_of_not h]; rfl

/-- ping-pong (3): cancellation -/
lemma pp3 {a : Ltr d} {g : FreeGroup (Fin d)} (h : g ∈ cone (iv a)) : ltr a * g ∉ cone a := by
  simp only [cone, Set.mem_setOf_eq] at h ⊢
  rcases hw : g.toWord with _ | ⟨hd, tl⟩
  · rw [hw] at h; simp at h
  · rw [hw] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [toWord_ltr_mul_of_eq hw]
    have hr := (FreeGroup.isReduced_toWord (x := g))
    rw [hw] at hr
    rcases tl with _ | ⟨b, tl'⟩
    · simp
    · simp only [List.head?_cons, Option.some.injEq]
      rintro rfl
      rw [FreeGroup.isReduced_cons_cons] at hr
      have := hr.1 rfl
      simp [iv] at this

open scoped ENNReal

section Abstract
open Classical

variable {Γ : Type*} [Group Γ]

noncomputable def En (φ : Γ → ℂ) : ℝ≥0∞ := ∑' u, ENNReal.ofReal (‖φ u‖ ^ 2)

lemma tsum_trans (w : Γ) (F : Γ → ℝ≥0∞) : ∑' u, F (w * u) = ∑' u, F u :=
  (Equiv.mulLeft w).tsum_eq F

lemma En_trans (w : Γ) (f : Γ → ℂ) : En (fun u => f (w * u)) = En f :=
  tsum_trans w (fun u => ENNReal.ofReal (‖f u‖ ^ 2))

lemma sq3 (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

lemma sq4 (a b c e : ℂ) :
    ‖a + b + c + e‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖e‖ ^ 2) := by
  have h : ‖a + b + c + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖e‖ :=
    (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)
  have h0 : 0 ≤ ‖a + b + c + e‖ := norm_nonneg _
  have h1 : ‖a + b + c + e‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖e‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖),
    sq_nonneg (‖a‖ - ‖e‖), sq_nonneg (‖b‖ - ‖e‖), sq_nonneg (‖c‖ - ‖e‖)]

lemma cs_sum {ι : Type*} (s : Finset ι) (z g : ι → ℂ) :
    ‖∑ p ∈ s, z p * g p‖ ^ 2 ≤ (∑ p ∈ s, ‖z p‖ ^ 2) * ∑ p ∈ s, ‖g p‖ ^ 2 := by
  have h1 : ‖∑ p ∈ s, z p * g p‖ ≤ ∑ p ∈ s, ‖z p‖ * ‖g p‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun p => ‖z p‖) (fun p => ‖g p‖)
  calc ‖∑ p ∈ s, z p * g p‖ ^ 2 ≤ (∑ p ∈ s, ‖z p‖ * ‖g p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma uniq_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (h : ∀ p ∈ s, ∀ q ∈ s, z p ≠ 0 → z q ≠ 0 → p = q) :
    ‖∑ p ∈ s, z p‖ ^ 2 ≤ ∑ p ∈ s, ‖z p‖ ^ 2 := by
  by_cases hex : ∃ p ∈ s, z p ≠ 0
  · obtain ⟨p, hp, hz⟩ := hex
    rw [Finset.sum_eq_single_of_mem p hp (fun q hq hqp => by
      by_contra hzq; exact hqp (h q hq p hp hzq hz))]
    exact Finset.single_le_sum (f := fun q => ‖z q‖ ^ 2) (fun q _ => by positivity) hp
  · simp only [not_exists, not_and, not_not] at hex
    rw [Finset.sum_eq_zero hex, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

lemma count_le {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (h : ∀ p ∈ s, ∀ q ∈ s, P p → P q → p = q) (a : ℝ≥0∞) :
    ∑ p ∈ s, (if P p then a else 0) ≤ a := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (s.filter P).card ≤ 1 := Finset.card_le_one.mpr (fun p hp q hq => by
    simp only [Finset.mem_filter] at hp hq; exact h p hp.1 q hq.1 hp.2 hq.2)
  calc ((s.filter P).card : ℝ≥0∞) * a ≤ 1 * a := by gcongr; exact_mod_cast this
    _ = a := one_mul a

lemma En_le_sum {ι : Type*} (s : Finset ι) (φ : Γ → ℂ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (g : ι → Γ → ℂ) (h : ∀ u, ‖φ u‖ ^ 2 ≤ ∑ i ∈ s, a i * ‖g i u‖ ^ 2) :
    En φ ≤ ∑ i ∈ s, ENNReal.ofReal (a i) * En (g i) := by
  unfold En
  calc ∑' u, ENNReal.ofReal (‖φ u‖ ^ 2)
      ≤ ∑' u, ∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (‖g i u‖ ^ 2) := by
        apply ENNReal.tsum_le_tsum
        intro u
        calc ENNReal.ofReal (‖φ u‖ ^ 2) ≤ ENNReal.ofReal (∑ i ∈ s, a i * ‖g i u‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal (h u)
          _ = ∑ i ∈ s, ENNReal.ofReal (a i * ‖g i u‖ ^ 2) :=
              ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (ha i) (by positivity))
          _ = _ := Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_mul (ha i))
    _ = ∑ i ∈ s, ∑' u, ENNReal.ofReal (a i) * ENNReal.ofReal (‖g i u‖ ^ 2) :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = _ := Finset.sum_congr rfl (fun i _ => ENNReal.tsum_mul_left)

end Abstract

section Parts

variable {Γ : Type*} [Group Γ]

lemma part00 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (c : ι₁ → ι₂ → ℂ) (w : ι₁ → ι₂ → Γ)
    (f : Γ → ℂ) (K : ι₁ → ι₂ → Γ → Prop) [∀ x y u, Decidable (K x y u)]
    (hK : ∀ u x y x' y', K x y u → K x' y' u → x = x' ∧ y = y') :
    En (fun u => ∑ x, ∑ y, if K x y u then c x y * f ((w x y)⁻¹ * u) else 0) ≤
      ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have key : ∀ u, ‖∑ x, ∑ y, (if K x y u then c x y * f ((w x y)⁻¹ * u) else 0)‖ ^ 2 ≤
      ∑ p : ι₁ × ι₂, ‖c p.1 p.2‖ ^ 2 * ‖f ((w p.1 p.2)⁻¹ * u)‖ ^ 2 := by
    intro u
    rw [← Fintype.sum_prod_type']
    refine (uniq_sum _ _ ?_).trans (Finset.sum_le_sum fun p _ => ?_)
    · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h1 h2
      have k1 : K x y u := by by_contra hk; simp [hk] at h1
      have k2 : K x' y' u := by by_contra hk; simp [hk] at h2
      obtain ⟨rfl, rfl⟩ := hK u x y x' y' k1 k2; rfl
    · split_ifs
      · rw [norm_mul, mul_pow]
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
  calc _ ≤ ∑ p : ι₁ × ι₂, ENNReal.ofReal (‖c p.1 p.2‖ ^ 2) *
        En (fun u => f ((w p.1 p.2)⁻¹ * u)) :=
        En_le_sum _ _ _ (fun p => by positivity) _ key
    _ = ∑ p : ι₁ × ι₂, ENNReal.ofReal (‖c p.1 p.2‖ ^ 2) * En f := by
        congr 1; ext p; rw [En_trans]
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity)]
        simp only [Fintype.sum_prod_type]

/-- translated counting bound -/
lemma trans_count {ι : Type*} [Fintype ι] (w : ι → Γ) (f : Γ → ℂ) (K : ι → Γ → Prop)
    [∀ p u, Decidable (K p u)] (hK : ∀ h p q, K p (w p * h) → K q (w q * h) → p = q) :
    ∑ p, En (fun u => if K p u then f ((w p)⁻¹ * u) else 0) ≤ En f := by
  unfold En
  calc ∑ p, ∑' u, ENNReal.ofReal (‖(if K p u then f ((w p)⁻¹ * u) else 0)‖ ^ 2)
      = ∑ p, ∑' h, ENNReal.ofReal
          (‖(if K p (w p * h) then f ((w p)⁻¹ * (w p * h)) else 0)‖ ^ 2) := by
        congr 1; ext p
        exact (tsum_trans (w p)
          (fun u => ENNReal.ofReal (‖(if K p u then f ((w p)⁻¹ * u) else 0)‖ ^ 2))).symm
    _ = ∑' h, ∑ p, ENNReal.ofReal
          (‖(if K p (w p * h) then f ((w p)⁻¹ * (w p * h)) else 0)‖ ^ 2) :=
        (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ ≤ ∑' h, ENNReal.ofReal (‖f h‖ ^ 2) := by
        apply ENNReal.tsum_le_tsum; intro h
        have : ∀ p, ENNReal.ofReal
            (‖(if K p (w p * h) then f ((w p)⁻¹ * (w p * h)) else 0)‖ ^ 2) =
            if K p (w p * h) then ENNReal.ofReal (‖f h‖ ^ 2) else 0 := by
          intro p; split_ifs <;> simp
        simp_rw [this]
        exact count_le _ _ (fun p _ q _ hp hq => hK h p q hp hq) _

lemma part11 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (c : ι₁ → ι₂ → ℂ) (w : ι₁ → ι₂ → Γ)
    (f : Γ → ℂ) (K : ι₁ → ι₂ → Γ → Prop) [∀ x y u, Decidable (K x y u)]
    (hK : ∀ h x y x' y', K x y (w x y * h) → K x' y' (w x' y' * h) → x = x' ∧ y = y') :
    En (fun u => ∑ x, ∑ y, if K x y u then c x y * f ((w x y)⁻¹ * u) else 0) ≤
      ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have key : ∀ u, ‖∑ x, ∑ y, (if K x y u then c x y * f ((w x y)⁻¹ * u) else 0)‖ ^ 2 ≤
      ∑ p : ι₁ × ι₂, (∑ x, ∑ y, ‖c x y‖ ^ 2) *
        ‖(fun (p : ι₁ × ι₂) u => if K p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p u‖ ^ 2 := by
    intro u
    have hs : (∑ x, ∑ y, (if K x y u then c x y * f ((w x y)⁻¹ * u) else 0)) =
        ∑ p : ι₁ × ι₂, c p.1 p.2 *
          (fun (p : ι₁ × ι₂) u => if K p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p u := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    have hc : (∑ x, ∑ y, ‖c x y‖ ^ 2) = ∑ p : ι₁ × ι₂, ‖c p.1 p.2‖ ^ 2 := by
      simp only [Fintype.sum_prod_type]
    rw [hs, ← Finset.mul_sum, hc]
    exact cs_sum _ _ _
  calc _ ≤ ∑ p : ι₁ × ι₂, ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) *
        En ((fun (p : ι₁ × ι₂) u => if K p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p) :=
        En_le_sum _ _ _ (fun p => by positivity) _ key
    _ = ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) *
        ∑ p : ι₁ × ι₂, En (fun u => if K p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        have hK' : ∀ (h : Γ) (p q : ι₁ × ι₂), K p.1 p.2 (w p.1 p.2 * h) →
            K q.1 q.2 (w q.1 q.2 * h) → p = q := by
          intro h p q hp hq
          obtain ⟨h1, h2⟩ := hK h p.1 p.2 q.1 q.2 hp hq
          exact Prod.ext h1 h2
        have T := trans_count (ι := ι₁ × ι₂) (fun p => w p.1 p.2) f (fun p u => K p.1 p.2 u) hK'
        gcongr

lemma partMixed {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (c : ι₁ → ι₂ → ℂ)
    (w : ι₁ → ι₂ → Γ) (f : Γ → ℂ) (I : ι₁ → Γ → Prop) (J : ι₁ → ι₂ → Γ → Prop)
    [∀ x u, Decidable (I x u)] [∀ x y u, Decidable (J x y u)]
    (hI : ∀ u x x', I x u → I x' u → x = x')
    (hJ : ∀ h x y y', J x y (w x y * h) → J x y' (w x y' * h) → y = y') :
    En (fun u => ∑ x, ∑ y, if I x u ∧ J x y u then c x y * f ((w x y)⁻¹ * u) else 0) ≤
      ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have key : ∀ u, ‖∑ x, ∑ y, (if I x u ∧ J x y u then c x y * f ((w x y)⁻¹ * u) else 0)‖ ^ 2 ≤
      ∑ p : ι₁ × ι₂, (∑ y', ‖c p.1 y'‖ ^ 2) *
        ‖(fun (p : ι₁ × ι₂) u => if J p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p u‖ ^ 2 := by
    intro u
    have e1 : ∀ x, (∑ y, if I x u ∧ J x y u then c x y * f ((w x y)⁻¹ * u) else 0) =
        if I x u then ∑ y, c x y * (if J x y u then f ((w x y)⁻¹ * u) else 0) else 0 := by
      intro x
      by_cases hx : I x u
      · rw [if_pos hx]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hx, true_and]
        split_ifs <;> simp
      · rw [if_neg hx]
        exact Finset.sum_eq_zero fun y _ => by simp [hx]
    simp_rw [e1]
    calc ‖∑ x, if I x u then ∑ y, c x y * (if J x y u then f ((w x y)⁻¹ * u) else 0) else 0‖ ^ 2
        ≤ ∑ x, ‖if I x u then ∑ y, c x y * (if J x y u then f ((w x y)⁻¹ * u) else 0)
            else 0‖ ^ 2 := by
          apply uniq_sum; intro x _ x' _ h1 h2
          have k1 : I x u := by by_contra hk; simp [hk] at h1
          have k2 : I x' u := by by_contra hk; simp [hk] at h2
          exact hI u x x' k1 k2
      _ ≤ ∑ x, ‖∑ y, c x y * (if J x y u then f ((w x y)⁻¹ * u) else 0)‖ ^ 2 := by
          apply Finset.sum_le_sum; intro x _; split_ifs
          · exact le_rfl
          · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            positivity
      _ ≤ ∑ x, (∑ y, ‖c x y‖ ^ 2) * ∑ y, ‖(if J x y u then f ((w x y)⁻¹ * u) else 0)‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => cs_sum _ _ _
      _ = _ := by
          simp only [Fintype.sum_prod_type, Finset.mul_sum]
  calc _ ≤ ∑ p : ι₁ × ι₂, ENNReal.ofReal (∑ y', ‖c p.1 y'‖ ^ 2) *
        En ((fun (p : ι₁ × ι₂) u => if J p.1 p.2 u then f ((w p.1 p.2)⁻¹ * u) else 0) p) :=
        En_le_sum _ _ _ (fun p => by positivity) _ key
    _ = ∑ x, ENNReal.ofReal (∑ y', ‖c x y'‖ ^ 2) *
        ∑ y, En (fun u => if J x y u then f ((w x y)⁻¹ * u) else 0) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
    _ ≤ ∑ x, ENNReal.ofReal (∑ y', ‖c x y'‖ ^ 2) * En f := by
        gcongr with x
        exact trans_count (fun y => w x y) f (fun y u => J x y u)
          (fun h y y' hy hy' => hJ h x y y' hy hy')
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]

end Parts

section HG
open Classical

variable {Γ : Type*} [Group Γ]

/-- a ping-pong system on `Γ` indexed by letters `L` -/
structure PP (Γ L : Type*) [Group Γ] where
  ι : L → L
  e : L → Γ
  C : L → Set Γ
  ιι : ∀ a, ι (ι a) = a
  disj : ∀ {a b : L} {u : Γ}, u ∈ C a → u ∈ C b → a = b
  p2 : ∀ {a : L} {u : Γ}, u ∉ C (ι a) → e a * u ∈ C a
  p3 : ∀ {a : L} {u : Γ}, u ∈ C (ι a) → e a * u ∉ C a

lemma PP.mem_of_not {L : Type*} (P : PP Γ L) {a : L} {u : Γ} (h : P.e a * u ∉ P.C a) :
    u ∈ P.C (P.ι a) := by
  by_contra hu; exact h (P.p2 hu)

lemma PP.ι_inj {L : Type*} (P : PP Γ L) {a b : L} (h : P.ι a = P.ι b) : a = b := by
  rw [← P.ιι a, h, P.ιι]

lemma En_split3 (T A B D : Γ → ℂ) (h : ∀ u, T u = A u + B u + D u) :
    En T ≤ 3 * (En A + En B + En D) := by
  unfold En
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro u
  rw [h u]
  calc ENNReal.ofReal (‖A u + B u + D u‖ ^ 2)
      ≤ ENNReal.ofReal (3 * (‖A u‖ ^ 2 + ‖B u‖ ^ 2 + ‖D u‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal (sq3 _ _ _)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        simp

lemma En_split4 (T A B D E : Γ → ℂ) (h : ∀ u, T u = A u + B u + D u + E u) :
    En T ≤ 4 * (En A + En B + En D + En E) := by
  unfold En
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro u
  rw [h u]
  calc ENNReal.ofReal (‖A u + B u + D u + E u‖ ^ 2)
      ≤ ENNReal.ofReal (4 * (‖A u‖ ^ 2 + ‖B u‖ ^ 2 + ‖D u‖ ^ 2 + ‖E u‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal (sq4 _ _ _ _)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        simp

theorem hg2 {L : Type*} [Fintype L] (P : PP Γ L) (c : L → L → ℂ) (hc : ∀ x, c x (P.ι x) = 0)
    (f : Γ → ℂ) :
    En (fun u => ∑ x, ∑ y, c x y * f ((P.e x * P.e y)⁻¹ * u)) ≤
      9 * ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have e1 : ∀ x y (h : Γ), (P.e x)⁻¹ * (P.e x * P.e y * h) = P.e y * h := by
    intro x y h; rw [mul_assoc, inv_mul_cancel_left]
  have U0 : ∀ u x y x' y', ((P.e x)⁻¹ * u ∈ P.C y ∧ y ≠ P.ι x) →
      ((P.e x')⁻¹ * u ∈ P.C y' ∧ y' ≠ P.ι x') → x = x' ∧ y = y' := by
    rintro u x y x' y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    have hx : u ∈ P.C x := by
      have : (P.e x)⁻¹ * u ∉ P.C (P.ι x) := fun h => h2 (P.disj h1 h)
      simpa using P.p2 this
    have hx' : u ∈ P.C x' := by
      have : (P.e x')⁻¹ * u ∉ P.C (P.ι x') := fun h => h2' (P.disj h1' h)
      simpa using P.p2 this
    obtain rfl := P.disj hx hx'
    exact ⟨rfl, P.disj h1 h1'⟩
  have U1J : ∀ (h : Γ) x y y', (P.e x)⁻¹ * (P.e x * P.e y * h) ∉ P.C y →
      (P.e x)⁻¹ * (P.e x * P.e y' * h) ∉ P.C y' → y = y' := by
    intro h x y y' h1 h2
    rw [e1] at h1 h2
    exact P.ι_inj (P.disj (P.mem_of_not h1) (P.mem_of_not h2))
  have U2 : ∀ (h : Γ) x y x' y',
      ((P.e x)⁻¹ * (P.e x * P.e y * h) ∉ P.C y ∧ P.e x * P.e y * h ∉ P.C x) →
      ((P.e x')⁻¹ * (P.e x' * P.e y' * h) ∉ P.C y' ∧ P.e x' * P.e y' * h ∉ P.C x') →
      x = x' ∧ y = y' := by
    rintro h x y x' y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    rw [e1] at h1 h1'
    obtain rfl := P.ι_inj (P.disj (P.mem_of_not h1) (P.mem_of_not h1'))
    rw [mul_assoc] at h2 h2'
    exact ⟨P.ι_inj (P.disj (P.mem_of_not h2) (P.mem_of_not h2')), rfl⟩
  have b0 := part00 c (fun x y => P.e x * P.e y) f
    (fun x y u => (P.e x)⁻¹ * u ∈ P.C y ∧ y ≠ P.ι x) U0
  have b1 := partMixed c (fun x y => P.e x * P.e y) f (fun x u => u ∈ P.C x)
    (fun x y u => (P.e x)⁻¹ * u ∉ P.C y) (fun u x x' => P.disj) U1J
  have b2 := part11 c (fun x y => P.e x * P.e y) f
    (fun x y u => (P.e x)⁻¹ * u ∉ P.C y ∧ u ∉ P.C x) U2
  refine (En_split3 _
    (fun u => ∑ x, ∑ y, if (P.e x)⁻¹ * u ∈ P.C y ∧ y ≠ P.ι x then
      c x y * f ((P.e x * P.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if u ∈ P.C x ∧ (P.e x)⁻¹ * u ∉ P.C y then
      c x y * f ((P.e x * P.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if (P.e x)⁻¹ * u ∉ P.C y ∧ u ∉ P.C x then
      c x y * f ((P.e x * P.e y)⁻¹ * u) else 0) ?_).trans ?_
  · intro u
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = P.ι x
    · subst hy; simp [hc]
    · by_cases h1 : (P.e x)⁻¹ * u ∈ P.C y
      · simp [h1, hy]
      · by_cases h2 : u ∈ P.C x
        · simp [h1, h2]
        · simp [h1, h2]
  · calc _ ≤ 3 * (ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f) :=
          mul_le_mul' le_rfl (add_le_add (add_le_add b0 b1) b2)
      _ = _ := by ring


theorem hg11 {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂] (P : PP Γ L₁) (Q : PP Γ L₂)
    (comm : ∀ x y, P.e x * Q.e y = Q.e y * P.e x)
    (invP : ∀ x y u, Q.e y * u ∈ P.C x ↔ u ∈ P.C x)
    (invQ : ∀ x y u, P.e x * u ∈ Q.C y ↔ u ∈ Q.C y)
    (c : L₁ → L₂ → ℂ) (f : Γ → ℂ) :
    En (fun u => ∑ x, ∑ y, c x y * f ((P.e x * Q.e y)⁻¹ * u)) ≤
      16 * ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f := by
  have tP : ∀ x y (h : Γ), P.e x * Q.e y * h ∉ P.C x → h ∈ P.C (P.ι x) := by
    intro x y h hh
    rw [mul_assoc] at hh
    exact (invP _ _ _).1 (P.mem_of_not hh)
  have tQ : ∀ x y (h : Γ), P.e x * Q.e y * h ∉ Q.C y → h ∈ Q.C (Q.ι y) := by
    intro x y h hh
    rw [comm, mul_assoc] at hh
    exact (invQ _ _ _).1 (Q.mem_of_not hh)
  have tP' : ∀ y x (h : Γ), (fun y x => P.e x * Q.e y) y x * h ∉ P.C x →
      h ∈ P.C (P.ι x) := fun y x h hh => tP x y h hh
  have b00 := part00 c (fun x y => P.e x * Q.e y) f (fun x y u => u ∈ P.C x ∧ u ∈ Q.C y)
    (fun u x y x' y' h1 h2 => ⟨P.disj h1.1 h2.1, Q.disj h1.2 h2.2⟩)
  have b11 := part11 c (fun x y => P.e x * Q.e y) f (fun x y u => u ∉ P.C x ∧ u ∉ Q.C y)
    (fun h x y x' y' h1 h2 => ⟨P.ι_inj (P.disj (tP x y h h1.1) (tP x' y' h h2.1)),
      Q.ι_inj (Q.disj (tQ x y h h1.2) (tQ x' y' h h2.2))⟩)
  have b01 := partMixed c (fun x y => P.e x * Q.e y) f (fun x u => u ∈ P.C x)
    (fun x y u => u ∉ Q.C y) (fun u x x' => P.disj)
    (fun h x y y' h1 h2 => Q.ι_inj (Q.disj (tQ x y h h1) (tQ x y' h h2)))
  have b10 := partMixed (fun y x => c x y) (fun y x => P.e x * Q.e y) f (fun y u => u ∈ Q.C y)
    (fun y x u => u ∉ P.C x) (fun u y y' => Q.disj)
    (fun h y x x' h1 h2 => P.ι_inj (P.disj (tP' y x h h1) (tP' y x' h h2)))
  have hcs : (∑ y, ∑ x, ‖c x y‖ ^ 2) = ∑ x, ∑ y, ‖c x y‖ ^ 2 := Finset.sum_comm
  rw [hcs] at b10
  have hfun : (fun u => ∑ y, ∑ x, if u ∈ Q.C y ∧ u ∉ P.C x then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0) =
      (fun u => ∑ x, ∑ y, if u ∈ Q.C y ∧ u ∉ P.C x then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0) := by
    funext u; exact Finset.sum_comm
  rw [hfun] at b10
  refine (En_split4 _
    (fun u => ∑ x, ∑ y, if u ∈ P.C x ∧ u ∈ Q.C y then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if u ∉ P.C x ∧ u ∉ Q.C y then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if u ∈ P.C x ∧ u ∉ Q.C y then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0)
    (fun u => ∑ x, ∑ y, if u ∈ Q.C y ∧ u ∉ P.C x then
      c x y * f ((P.e x * Q.e y)⁻¹ * u) else 0) ?_).trans ?_
  · intro u
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : u ∈ P.C x <;> by_cases h2 : u ∈ Q.C y <;> simp [h1, h2]
  · calc _ ≤ 4 * (ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f +
          ENNReal.ofReal (∑ x, ∑ y, ‖c x y‖ ^ 2) * En f) :=
          mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add b00 b11) b01) b10)
      _ = _ := by ring

end HG

section Concrete

variable {r d : ℕ}

def ej (j : Fin r) (a : Ltr d) : G r d := Pi.mulSingle j (ltr a)

lemma ej_mul_apply_same (j : Fin r) (a : Ltr d) (u : G r d) : (ej j a * u) j = ltr a * u j := by
  simp [ej]

lemma ej_mul_apply_ne {i j : Fin r} (h : i ≠ j) (a : Ltr d) (u : G r d) : (ej j a * u) i = u i := by
  simp [ej, Pi.mulSingle_eq_of_ne h]

lemma ej_iv (j : Fin r) (a : Ltr d) : ej j (iv a) = (ej j a)⁻¹ := by
  simp [ej, ltr_iv, Pi.mulSingle_inv]

lemma ej_comm {j l : Fin r} (h : j ≠ l) (a b : Ltr d) : ej j a * ej l b = ej l b * ej j a := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [ej, Pi.mulSingle_eq_of_ne h]
  · by_cases hil : i = l
    · subst hil; simp [ej, Pi.mulSingle_eq_of_ne hij]
    · simp [ej, Pi.mulSingle_eq_of_ne hij, Pi.mulSingle_eq_of_ne hil]

lemma branch_eq (b : Branch r d) : branch b = ej b.1 b.2 := by
  obtain ⟨j, i, e⟩ := b
  cases e
  · simp only [branch, gen, ej, ltr, Bool.false_eq_true, if_false]
    rw [← Pi.mulSingle_inv]
    congr 1
  · simp only [branch, gen, ej, ltr, if_true]
    rfl

/-- the ping-pong system of the `j`-th factor -/
def ppj (r d : ℕ) (j : Fin r) : PP (G r d) (Ltr d) where
  ι := iv
  e := ej j
  C := fun a => {u | u j ∈ cone a}
  ιι := iv_iv
  disj := fun {_ _ _} h1 h2 => cone_disj h1 h2
  p2 := fun {a u} h => by
    show (ej j a * u) j ∈ cone a
    rw [ej_mul_apply_same]; exact pp2 h
  p3 := fun {a u} h => by
    show (ej j a * u) j ∉ cone a
    rw [ej_mul_apply_same]; exact pp3 h

lemma leftReg_apply {Γ : Type*} [Group Γ] (g : Γ) (f : L2 Γ) (u : Γ) :
    (leftReg g f) u = f (g⁻¹ * u) := rfl

lemma eval_sum {Γ : Type*} [Group Γ] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c : ι₁ → ι₂ → ℂ) (w : ι₁ → ι₂ → Γ) (f : L2 Γ) (u : Γ) :
    ((∑ x, ∑ y, c x y • leftReg (w x y)) f) u = ∑ x, ∑ y, c x y * f ((w x y)⁻¹ * u) := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftReg_apply]

lemma En_lp {Γ : Type*} (f : L2 Γ) : En (fun u => f u) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp f
  have hs := (lp.memℓp f).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 hs
  unfold En
  rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun u => by positivity) hs]

lemma opnorm_le_of_En {Γ : Type*} [Group Γ] (T : L2 Γ →L[ℂ] L2 Γ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ f : L2 Γ, En (fun u => T f u) ≤ ENNReal.ofReal (B ^ 2) * En (fun u => f u)) :
    ‖T‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound T hB (fun f => ?_)
  have h1 := h f
  rw [En_lp, En_lp, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : ‖T f‖ ^ 2 ≤ (B * ‖f‖) ^ 2 := by rw [mul_pow]; exact h1
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2

theorem sector_same (j : Fin r) (c : Ltr d → Ltr d → ℂ) (hc : ∀ x, c x (iv x) = 0) :
    ‖∑ x, ∑ y, c x y • leftReg (ej j x * ej j y)‖ ≤
      3 * Real.sqrt (∑ x, ∑ y, ‖c x y‖ ^ 2) := by
  apply opnorm_le_of_En _ _ (by positivity)
  intro f
  have h := hg2 (ppj r d j) c hc (fun u => f u)
  have e1 : (fun u => ((∑ x, ∑ y, c x y • leftReg (ej j x * ej j y)) f) u) =
      (fun u => ∑ x, ∑ y, c x y * f (((ppj r d j).e x * (ppj r d j).e y)⁻¹ * u)) := by
    funext u; rw [eval_sum]; rfl
  rw [e1]
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem sector_mixed {j l : Fin r} (hjl : j ≠ l) (c : Ltr d → Ltr d → ℂ) :
    ‖∑ x, ∑ y, c x y • leftReg (ej j x * ej l y)‖ ≤
      4 * Real.sqrt (∑ x, ∑ y, ‖c x y‖ ^ 2) := by
  apply opnorm_le_of_En _ _ (by positivity)
  intro f
  have h := hg11 (ppj r d j) (ppj r d l) (fun x y => ej_comm hjl x y)
    (fun x y u => by
      show (ej l y * u) j ∈ cone x ↔ u j ∈ cone x
      rw [ej_mul_apply_ne hjl])
    (fun x y u => by
      show (ej j x * u) l ∈ cone y ↔ u l ∈ cone y
      rw [ej_mul_apply_ne (Ne.symm hjl)])
    c (fun u => f u)
  have e1 : (fun u => ((∑ x, ∑ y, c x y • leftReg (ej j x * ej l y)) f) u) =
      (fun u => ∑ x, ∑ y, c x y * f (((ppj r d j).e x * (ppj r d l).e y)⁻¹ * u)) := by
    funext u; rw [eval_sum]; rfl
  rw [e1]
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by norm_num)]
  norm_num


lemma ltr_injective : Function.Injective (ltr (d := d)) := by
  intro a b h
  have h2 := congrArg FreeGroup.toWord h
  simp only [ltr, FreeGroup.toWord_mk, FreeGroup.reduce_singleton, List.cons.injEq,
    and_true] at h2
  exact h2

lemma ltr_ne_one (a : Ltr d) : ltr a ≠ 1 := by
  intro h
  have h2 := congrArg FreeGroup.toWord h
  simp [ltr, FreeGroup.toWord_mk] at h2

lemma branch_injective : Function.Injective (branch (r := r) (d := d)) := by
  intro b b' h
  rw [branch_eq, branch_eq] at h
  obtain ⟨j, a⟩ := b
  obtain ⟨l, a'⟩ := b'
  simp only at h
  by_cases hjl : j = l
  · subst hjl
    have := congrFun h j
    simp only [ej, Pi.mulSingle_eq_same] at this
    rw [ltr_injective this]
  · exfalso
    have := congrFun h j
    simp only [ej, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hjl] at this
    exact ltr_ne_one a this

/-- branch labels as elements of `S r d` -/
def bS (b : Branch r d) : S r d := ⟨branch b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩

lemma bS_bijective : Function.Bijective (bS (r := r) (d := d)) := by
  constructor
  · intro b b' h
    exact branch_injective (congrArg Subtype.val h)
  · rintro ⟨g, hg⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨b, rfl⟩

lemma bS_val (b : Branch r d) : ((bS b : S r d) : G r d) = ej b.1 b.2 := branch_eq b

lemma reindex {M : Type*} [AddCommMonoid M] (Φ : S r d → S r d → M) :
    ∑ s, ∑ t, Φ s t = ∑ j, ∑ l, ∑ x, ∑ y, Φ (bS (j, iv x)) (bS (l, y)) := by
  have hb := bS_bijective (r := r) (d := d)
  calc ∑ s, ∑ t, Φ s t = ∑ b, ∑ t, Φ (bS b) t := (hb.sum_comp (fun s => ∑ t, Φ s t)).symm
    _ = ∑ b, ∑ b', Φ (bS b) (bS b') := by
        refine Finset.sum_congr rfl fun b _ => ?_
        exact (hb.sum_comp (fun t => Φ (bS b) t)).symm
    _ = ∑ j, ∑ a, ∑ l, ∑ a', Φ (bS (j, a)) (bS (l, a')) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
    _ = ∑ j, ∑ x, ∑ l, ∑ y, Φ (bS (j, iv x)) (bS (l, y)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Equiv.sum_comp (Function.Involutive.toPerm iv iv_iv)
          (fun a => ∑ l, ∑ a', Φ (bS (j, a)) (bS (l, a')))).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_comm

lemma reindex_diag {M : Type*} [AddCommMonoid M] (Φ : S r d → M) :
    ∑ s, Φ s = ∑ j, ∑ x, Φ (bS (j, iv x)) := by
  have hb := bS_bijective (r := r) (d := d)
  rw [← hb.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Equiv.sum_comp (Function.Involutive.toPerm iv iv_iv) (fun a => Φ (bS (j, a)))).symm

lemma sum_sum_ite_and {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [AddCommMonoid M] (a : α) (b : β) (F : α → β → M) :
    ∑ l, ∑ y, (if a = l ∧ y = b then F l y else 0) = F a b := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']


theorem Q_bound (A : Matrix (S r d) (S r d) ℂ) (hA : Admissible A) :
    ‖∑ s, ∑ t, A s t • leftReg (((s : G r d))⁻¹ * (t : G r d))‖ ≤
      Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r) := by
  obtain ⟨-, htr, hhs⟩ := hA
  set A'' : Fin r → Fin r → Ltr d → Ltr d → ℂ := fun j l x y => A (bS (j, iv x)) (bS (l, y))
    with hA''
  set c : Fin r → Fin r → Ltr d → Ltr d → ℂ :=
    fun j l x y => if j = l ∧ y = iv x then 0 else A'' j l x y with hc
  have hval : ∀ j l x y, ((bS (j, iv x) : S r d) : G r d)⁻¹ * ((bS (l, y) : S r d) : G r d) =
      ej j x * ej l y := by
    intro j l x y
    rw [bS_val, bS_val, ej_iv, inv_inv]
  -- the trace in branch coordinates
  have htr' : ∑ j, ∑ x, A'' j j x (iv x) = 0 := by
    have := reindex_diag (r := r) (d := d) (fun s => A s s)
    rw [← this]
    exact htr
  have hQ : ∑ s, ∑ t, A s t • leftReg (((s : G r d))⁻¹ * (t : G r d)) =
      ∑ j, ∑ l, ∑ x, ∑ y, c j l x y • leftReg (ej j x * ej l y) := by
    rw [reindex (fun s t => A s t • leftReg (((s : G r d))⁻¹ * (t : G r d)))]
    simp_rw [hval]
    have hsplit : ∀ j l x y, A'' j l x y • leftReg (ej j x * ej l y) =
        c j l x y • leftReg (ej j x * ej l y) +
        (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y) := by
      intro j l x y
      simp only [hc]
      split_ifs <;> simp
    have hdiag : ∑ j, ∑ l, ∑ x, ∑ y,
        (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y) =
        (0 : L2 (G r d) →L[ℂ] L2 (G r d)) := by
      have h1 : ∀ j x, ∑ l, ∑ y,
          (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y) =
          A'' j j x (iv x) • leftReg (1 : G r d) := by
        intro j x
        have := sum_sum_ite_and j (iv x)
          (fun l y => A'' j l x y • leftReg (ej j x * ej l y))
        rw [ej_iv, mul_inv_cancel] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      calc _ = ∑ j, ∑ x, ∑ l, ∑ y,
            (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j, ∑ x, A'' j j x (iv x) • leftReg (1 : G r d) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => h1 j x
        _ = (∑ j, ∑ x, A'' j j x (iv x)) • leftReg (1 : G r d) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_smul]
        _ = 0 := by rw [htr', zero_smul]
    calc ∑ j, ∑ l, ∑ x, ∑ y, A'' j l x y • leftReg (ej j x * ej l y)
        = ∑ j, ∑ l, ∑ x, ∑ y, (c j l x y • leftReg (ej j x * ej l y) +
          (if j = l ∧ y = iv x then A'' j l x y else 0) • leftReg (ej j x * ej l y)) := by
          simp_rw [← hsplit]
      _ = _ := by
          simp only [Finset.sum_add_distrib, hdiag, add_zero]
  rw [hQ]
  have hsec : ∀ j l, ‖∑ x, ∑ y, c j l x y • leftReg (ej j x * ej l y)‖ ≤
      (if j = l then (3:ℝ) else 4) * Real.sqrt (∑ x, ∑ y, ‖c j l x y‖ ^ 2) := by
    intro j l
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl]
      exact sector_same j (c j j) (fun x => by simp [hc])
    · rw [if_neg hjl]
      exact sector_mixed hjl (c j l)
  set N : Fin r → Fin r → ℝ := fun j l => ∑ x, ∑ y, ‖c j l x y‖ ^ 2 with hN
  set B : Fin r → Fin r → ℝ := fun j l => if j = l then 3 else 4 with hB
  have hN0 : ∀ j l, 0 ≤ N j l := fun j l => by simp only [hN]; positivity
  have hNsum : ∑ j, ∑ l, N j l ≤ 1 := by
    have h1 : ∀ j l, N j l ≤ ∑ x, ∑ y, ‖A'' j l x y‖ ^ 2 := by
      intro j l
      simp only [hN]
      apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
      simp only [hc]; split_ifs
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · exact le_rfl
    have h2 : ∑ j, ∑ l, ∑ x, ∑ y, ‖A'' j l x y‖ ^ 2 = 1 := by
      have := reindex (r := r) (d := d) (fun s t => ‖A s t‖ ^ 2)
      rw [← this]
      have h3 : hsNorm A = 1 := hhs
      unfold hsNorm at h3
      rwa [Real.sqrt_eq_one] at h3
    calc ∑ j, ∑ l, N j l ≤ ∑ j, ∑ l, ∑ x, ∑ y, ‖A'' j l x y‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => h1 j l
      _ = 1 := h2
  have hBsum : ∑ j, ∑ l, B j l ^ 2 = 16 * (r : ℝ) ^ 2 - 7 * r := by
    have : ∀ j l, B j l ^ 2 = 16 - 7 * (if j = l then 1 else 0) := by
      intro j l; simp only [hB]; split_ifs <;> norm_num
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  calc ‖∑ j, ∑ l, ∑ x, ∑ y, c j l x y • leftReg (ej j x * ej l y)‖
      ≤ ∑ j, ∑ l, ‖∑ x, ∑ y, c j l x y • leftReg (ej j x * ej l y)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j, ∑ l, B j l * Real.sqrt (N j l) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hsec j l
    _ ≤ Real.sqrt (∑ j, ∑ l, B j l ^ 2) * Real.sqrt (∑ j, ∑ l, N j l) := by
        rw [← Real.sqrt_mul (by positivity)]
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
          (fun p => B p.1 p.2) (fun p => Real.sqrt (N p.1 p.2))
        simp only [Fintype.sum_prod_type] at this
        have hsq : ∀ j l, Real.sqrt (N j l) ^ 2 = N j l := fun j l => Real.sq_sqrt (hN0 j l)
        simp_rw [hsq] at this
        exact (le_abs_self _).trans (Real.abs_le_sqrt this)
    _ ≤ Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r) * Real.sqrt 1 := by
        rw [hBsum]; gcongr
    _ = _ := by rw [Real.sqrt_one, mul_one]

end Concrete

end P51

/-- **Proposition 5.1** (regular radius bound), arXiv:2609.18747v1, p. 18. For every `r, d ≥ 2`,
`Γ_{r,d} ≤ C_r = √(16r² − 7r)` (60). -/
theorem solution (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    GammaRD r d ≤ Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r) := by
  unfold GammaRD
  apply Real.sSup_le
  · rintro _ ⟨A, hA, rfl⟩
    exact P51.Q_bound A hA
  · positivity
