-- Prove2me | solution 1 for NonadaptiveSFT.corollary_17
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:51:52.703819+00:00
-- url     : https://prove2.me/submissions/9fff4877-9365-420b-b732-958f6d8315a8

import Mathlib
import Definitions.hex_ea.hex_15.Def_NonadaptiveSFT_Recovery

section
open scoped BigOperators

namespace NonadaptiveSFT.Dev.Lemma16

open NonadaptiveSFT

/-! ### Part 1: the lexicographic key is injective -/

def dig (B d : ℕ) (v : Fin d → ℕ) : ℕ := ∑ i : Fin d, v i * B ^ (d - 1 - (i : ℕ))

lemma dig_succ (B d : ℕ) (v : Fin (d + 1) → ℕ) :
    dig B (d + 1) v = v 0 * B ^ d + dig B d (fun i => v i.succ) := by
  unfold dig
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have : d + 1 - 1 - ((x : ℕ) + 1) = d - 1 - (x : ℕ) := by omega
  rw [this]

lemma dig_lt (B : ℕ) (hB : 1 ≤ B) (d : ℕ) (v : Fin d → ℕ) (hv : ∀ i, v i < B) :
    dig B d v < B ^ d := by
  induction d with
  | zero => simp [dig]
  | succ d ih =>
    rw [dig_succ]
    have h1 := ih (fun i => v i.succ) (fun i => hv _)
    have h2 : v 0 + 1 ≤ B := hv 0
    have h3 : (v 0 + 1) * B ^ d ≤ B * B ^ d := Nat.mul_le_mul_right _ h2
    rw [pow_succ]
    nlinarith

lemma dig_inj (B : ℕ) (hB : 1 ≤ B) (d : ℕ) (v w : Fin d → ℕ) (hv : ∀ i, v i < B)
    (hw : ∀ i, w i < B) (h : dig B d v = dig B d w) : v = w := by
  induction d with
  | zero => funext i; exact i.elim0
  | succ d ih =>
    rw [dig_succ, dig_succ] at h
    have hr1 := dig_lt B hB d (fun i => v i.succ) (fun i => hv _)
    have hr2 := dig_lt B hB d (fun i => w i.succ) (fun i => hw _)
    have hpos : 0 < B ^ d := by positivity
    have hd : v 0 = w 0 := by
      have e1 : (v 0 * B ^ d + dig B d (fun i => v i.succ)) / B ^ d = v 0 := by
        rw [mul_comm (v 0), Nat.mul_add_div hpos, Nat.div_eq_of_lt hr1]; simp
      have e2 : (w 0 * B ^ d + dig B d (fun i => w i.succ)) / B ^ d = w 0 := by
        rw [mul_comm (w 0), Nat.mul_add_div hpos, Nat.div_eq_of_lt hr2]; simp
      rw [← e1, ← e2, h]
    rw [hd] at h
    have h' := Nat.add_left_cancel h
    have := ih (fun i => v i.succ) (fun i => w i.succ) (fun i => hv _) (fun i => hw _) h'
    funext i
    refine Fin.cases hd (fun j => ?_) i
    exact congrFun this j

lemma lexKey_inj (a d : ℕ) : Function.Injective (lexKey a d) := by
  intro f g hfg
  have hB : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  have h : dig (2 ^ a) d (fun i => (f i).val) = dig (2 ^ a) d (fun i => (g i).val) := hfg
  have := dig_inj (2 ^ a) hB d _ _ (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _) h
  funext i
  exact ZMod.val_injective _ (congrFun this i)

/-! ### Part 2: |Ω| < 17 s (copied selection-count lemmas) -/

section sel
variable {ι : Type*} [Fintype ι]

open Classical in
/-- Beaters of `f`. -/
noncomputable def beat (key : ι → ℕ) (Y : ι → ℂ) (f : ι) : Finset ι :=
  Finset.univ.filter fun g => ‖Y f‖ < ‖Y g‖ ∨ (‖Y g‖ = ‖Y f‖ ∧ key g < key f)

lemma mem_selected (key : ι → ℕ) (k : ℕ) (Y : ι → ℂ) (f : ι) :
    f ∈ selected key k Y ↔ (beat key Y f).card < k := by
  classical
  unfold selected beat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma beat_total (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) (f g : ι)
    (hfg : f ≠ g) : g ∈ beat key Y f ∨ f ∈ beat key Y g := by
  classical
  unfold beat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hk : key f ≠ key g := fun h => hfg (hkey h)
  rcases lt_trichotomy ‖Y f‖ ‖Y g‖ with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hk with h2 | h2
    · exact Or.inr (Or.inr ⟨h, h2⟩)
    · exact Or.inl (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

lemma beat_trans (key : ι → ℕ) (Y : ι → ℂ) (f g : ι) (h : g ∈ beat key Y f) :
    beat key Y g ⊆ beat key Y f := by
  classical
  intro x hx
  unfold beat at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  rcases h with h | ⟨h1, h2⟩ <;> rcases hx with hx | ⟨hx1, hx2⟩
  · exact Or.inl (lt_trans h hx)
  · exact Or.inl (hx1 ▸ h)
  · exact Or.inl (h1 ▸ hx)
  · exact Or.inr ⟨hx1.trans h1, lt_trans hx2 h2⟩

lemma beat_self (key : ι → ℕ) (Y : ι → ℂ) (f : ι) : f ∉ beat key Y f := by
  classical
  unfold beat
  simp

lemma beat_inj (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) :
    Function.Injective fun f => (beat key Y f).card := by
  intro f g hfg
  by_contra hne
  simp only at hfg
  rcases beat_total key hkey Y f g hne with h | h
  · have hs : beat key Y g ⊂ beat key Y f :=
      Finset.ssubset_iff_subset_ne.2 ⟨beat_trans key Y f g h, fun e => by
        rw [← e] at h; exact beat_self key Y g h⟩
    have := Finset.card_lt_card hs
    omega
  · have hs : beat key Y f ⊂ beat key Y g :=
      Finset.ssubset_iff_subset_ne.2 ⟨beat_trans key Y g f h, fun e => by
        rw [← e] at h; exact beat_self key Y f h⟩
    have := Finset.card_lt_card hs
    omega

lemma card_selected (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) (k : ℕ)
    (hk : k ≤ Fintype.card ι) : (selected key k Y).card = k := by
  classical
  set r : ι → ℕ := fun f => (beat key Y f).card with hr
  have hinj : Function.Injective r := beat_inj key hkey Y
  have hlt : ∀ f, r f < Fintype.card ι := by
    intro f
    have : beat key Y f ⊆ Finset.univ.erase f := fun g hg => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact beat_self key Y _ hg
    have h2 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h2
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨f⟩
    simp only [hr]; omega
  have himg : Finset.univ.image r = Finset.range (Fintype.card ι) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨f, rfl⟩ := hx
      exact Finset.mem_range.2 (hlt f)
    · rw [Finset.card_image_of_injective _ hinj]; simp
  have : (selected key k Y).image r = Finset.range k := by
    ext x
    simp only [Finset.mem_image, mem_selected, Finset.mem_range]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hx
      have : x ∈ Finset.univ.image r := by rw [himg]; exact Finset.mem_range.2 (by omega)
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
      obtain ⟨f, rfl⟩ := this
      exact ⟨f, hx, rfl⟩
  have h2 := congrArg Finset.card this
  rw [Finset.card_image_of_injective _ hinj] at h2
  simpa using h2

lemma l2_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : l2 v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold l2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]

end sel

lemma card_Omega (a d : ℕ) (s : ℕ) (hs : 2 ≤ s) (hsN : s < 2 ^ (a * d)) (τ : ℝ) (hτ : 0 ≤ τ)
    (X : G a d → ℂ) (h33 : sigma (lexKey a d) s (hat X) ^ 2 ≤ s * τ ^ 2) :
    ((Omega X τ).card : ℝ) < 17 * s := by
  classical
  set sel := selected (lexKey a d) s (hat X) with hsel
  have hcardG : Fintype.card (G a d) = 2 ^ (a * d) := by
    simp [G, ZMod.card, pow_mul, Fintype.card_fun]
  have hcs : sel.card = s :=
    card_selected (lexKey a d) (lexKey_inj a d) (hat X) s (by rw [hcardG]; exact hsN.le)
  set B := Omega X τ \ sel with hB
  have hsig : sigma (lexKey a d) s (hat X) ^ 2 = ∑ f, ‖(hat X - Hk (lexKey a d) s (hat X)) f‖ ^ 2 :=
    l2_sq _
  have hBsum : ∑ f ∈ B, ‖hat X f‖ ^ 2 ≤ sigma (lexKey a d) s (hat X) ^ 2 := by
    rw [hsig]
    calc ∑ f ∈ B, ‖hat X f‖ ^ 2
        = ∑ f ∈ B, ‖(hat X - Hk (lexKey a d) s (hat X)) f‖ ^ 2 := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hf' : f ∉ sel := (Finset.mem_sdiff.1 hf).2
          simp [Hk, ← hsel, hf']
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  have hBlt : (B.card : ℝ) < 16 * s := by
    rcases B.eq_empty_or_nonempty with he | hne
    · rw [he]; simp; positivity
    · have hlt : ∑ f ∈ B, (τ / 4) ^ 2 < ∑ f ∈ B, ‖hat X f‖ ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty hne fun f hf => ?_
        have h1 : τ / 4 < ‖hat X f‖ := by
          have := (Finset.mem_sdiff.1 hf).1
          simpa [Omega] using this
        have h0 : 0 ≤ τ / 4 := by positivity
        nlinarith
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hτ2 : 0 < τ := by
        by_contra hh
        have : τ = 0 := le_antisymm (not_lt.1 hh) hτ
        subst this
        simp at hlt
        have : (0:ℝ) ≤ ∑ f ∈ B, ‖hat X f‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith [hBsum, h33]
      have : (B.card : ℝ) * (τ / 4) ^ 2 < s * τ ^ 2 := lt_of_lt_of_le hlt (hBsum.trans h33)
      have h3 : 0 < τ ^ 2 := by positivity
      nlinarith
  have hsub : Omega X τ ⊆ B ∪ sel := by
    intro f hf
    by_cases h : f ∈ sel
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hf, h⟩)
  have h1 : (Omega X τ).card ≤ B.card + s := by
    calc (Omega X τ).card ≤ (B ∪ sel).card := Finset.card_le_card hsub
      _ ≤ B.card + sel.card := Finset.card_union_le _ _
      _ = _ := by rw [hcs]
  have h2 : ((Omega X τ).card : ℝ) ≤ B.card + s := by exact_mod_cast h1
  linarith

/-! ### Part 3: the abstract analytic estimate (40)-(42) -/

lemma geo_sum (n : ℕ) (T : ℕ → ℝ) (hpos : ∀ i, 1 ≤ i → i ≤ n → 0 < T i)
    (hhalf : ∀ i, 1 ≤ i → i + 2 ≤ n → T (i + 1) ≤ T i / 2) :
    ∀ j, 1 ≤ j → j + 1 ≤ n → ∑ i ∈ Finset.Icc 1 j, 1 / T i ^ 2 ≤ 4 / 3 / T j ^ 2 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro h
    have hp : 0 < T 1 ^ 2 := by have := hpos 1 le_rfl (by omega); positivity
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact div_le_div_of_nonneg_right (by norm_num) hp.le
  | succ j hj ih =>
    intro h
    have ih' := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hp1 : 0 < T (j + 1) := hpos _ (by omega) (by omega)
    have hp0 : 0 < T j := hpos _ hj (by omega)
    have hh := hhalf j hj (by omega)
    have h4 : 4 * T (j + 1) ^ 2 ≤ T j ^ 2 := by nlinarith
    have hmid : 4 / 3 / T j ^ 2 ≤ 1 / 3 / T (j + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (T (j+1))]
    calc _ ≤ 4 / 3 / T j ^ 2 + 1 / T (j + 1) ^ 2 := by linarith
      _ ≤ 1 / 3 / T (j + 1) ^ 2 + 1 / T (j + 1) ^ 2 := by linarith
      _ = 4 / 3 / T (j + 1) ^ 2 := by field_simp; norm_num

lemma per_f (n : ℕ) (T : ℕ → ℝ) (hpos : ∀ i, 1 ≤ i → i ≤ n → 0 < T i)
    (hhalf : ∀ i, 1 ≤ i → i + 2 ≤ n → T (i + 1) ≤ T i / 2) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 2 * T ℓ) (hx2 : 2 ≤ ℓ → x < T (ℓ - 1)) :
    ∑ i ∈ Finset.Icc 1 ℓ, x ^ 2 / T i ^ 2 < 16 / 3 := by
  have hpℓ : 0 < T ℓ := hpos ℓ hℓ1 hℓn
  have hlast : x ^ 2 / T ℓ ^ 2 < 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  rcases Nat.eq_or_lt_of_le hℓ1 with h1 | h2
  · subst h1
    simp only [Finset.Icc_self, Finset.sum_singleton]
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hxk : x < T k := by simpa using hx2 (by omega)
    have hpk : 0 < T k := hpos k hk1 (by omega)
    have hg := geo_sum n T hpos hhalf k hk1 hℓn
    have : ∑ i ∈ Finset.Icc 1 k, x ^ 2 / T i ^ 2 = x ^ 2 * ∑ i ∈ Finset.Icc 1 k, 1 / T i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this]
    have hx2' : x ^ 2 ≤ T k ^ 2 := by nlinarith
    have : x ^ 2 * ∑ i ∈ Finset.Icc 1 k, 1 / T i ^ 2 ≤ T k ^ 2 * (4 / 3 / T k ^ 2) :=
      mul_le_mul hx2' hg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    have h43 : T k ^ 2 * (4 / 3 / T k ^ 2) = 4 / 3 := by field_simp
    linarith

lemma kappa_sum {ι : Type*} [DecidableEq ι] (Ω : Finset ι) (x : ι → ℝ) (hx : ∀ f, 0 ≤ x f)
    (n : ℕ) (S : ℕ → Finset ι) (T M : ℕ → ℝ) (c : ℝ)
    (hmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → S i ⊆ S j)
    (hpos : ∀ i, 1 ≤ i → i ≤ n → 0 < T i)
    (hhalf : ∀ i, 1 ≤ i → i + 2 ≤ n → T (i + 1) ≤ T i / 2)
    (hMpos : ∀ i, 1 ≤ i → i ≤ n → 0 < M i)
    (hxM : ∀ i, 1 ≤ i → i ≤ n → ∀ f ∈ Ω, f ∉ S i → x f ≤ M i)
    (hn : 1 ≤ n) (hT1 : M 1 = T 1)
    (hcomp : ∀ i, 2 ≤ i → i ≤ n → ∀ f ∈ Ω, f ∉ S i → x f < T (i - 1))
    (hupd : ∀ i, 2 ≤ i → i ≤ n → min (T (i - 1) / 2) (M i) ≤ T i)
    (hMbd : ∀ i, 1 ≤ i → i ≤ n → M i ^ 2 ≤ 12 * ∑ f ∈ Ω \ S i, x f ^ 2 + c) :
    ∑ i ∈ Finset.Icc 1 n, M i ^ 2 / T i ^ 2 ≤
      64 * (Ω.card : ℝ) + c * ∑ i ∈ Finset.Icc 1 n, 1 / T i ^ 2 := by
  -- per-f bound
  have hf : ∀ f ∈ Ω, ∑ i ∈ Finset.Icc 1 n, (if f ∉ S i then x f ^ 2 / T i ^ 2 else 0) ≤ 16 / 3 := by
    intro f hfΩ
    by_cases hex : ∃ i ∈ Finset.Icc 1 n, f ∉ S i
    · set F := (Finset.Icc 1 n).filter (fun i => f ∉ S i) with hF
      have hFne : F.Nonempty := by
        obtain ⟨i, hi, hfi⟩ := hex
        exact ⟨i, Finset.mem_filter.2 ⟨hi, hfi⟩⟩
      set ℓ := F.max' hFne with hℓ
      have hℓF : ℓ ∈ F := Finset.max'_mem F hFne
      have hℓ' := Finset.mem_filter.1 hℓF
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ'.1).1
      have hℓn : ℓ ≤ n := (Finset.mem_Icc.1 hℓ'.1).2
      have hfℓ : f ∉ S ℓ := hℓ'.2
      have hiff : ∀ i ∈ Finset.Icc 1 n, (f ∉ S i ↔ i ≤ ℓ) := by
        intro i hi
        constructor
        · intro h; exact Finset.le_max' F i (Finset.mem_filter.2 ⟨hi, h⟩)
        · intro h hmem
          exact hfℓ (hmono i ℓ (Finset.mem_Icc.1 hi).1 h hℓn hmem)
      have hsum : ∑ i ∈ Finset.Icc 1 n, (if f ∉ S i then x f ^ 2 / T i ^ 2 else 0)
          = ∑ i ∈ Finset.Icc 1 ℓ, x f ^ 2 / T i ^ 2 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hi, h⟩
          exact ⟨hi.1, (hiff i (Finset.mem_Icc.2 hi)).1 h⟩
        · rintro ⟨h1, h2⟩
          have hi : i ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨h1, h2.trans hℓn⟩
          exact ⟨⟨h1, h2.trans hℓn⟩, (hiff i hi).2 h2⟩
      rw [hsum]
      have hpℓ : 0 < T ℓ := hpos ℓ hℓ1 hℓn
      have hx1 : x f < 2 * T ℓ := by
        rcases Nat.eq_or_lt_of_le hℓ1 with h1 | h2
        · rw [← h1]
          have := hxM 1 le_rfl hn f hfΩ (h1 ▸ hfℓ)
          rw [hT1] at this
          have := hpos 1 le_rfl hn
          linarith
        · have hc := hcomp ℓ h2 hℓn f hfΩ hfℓ
          have hm := hxM ℓ hℓ1 hℓn f hfΩ hfℓ
          have hmp := hMpos ℓ hℓ1 hℓn
          have hu := hupd ℓ h2 hℓn
          rcases le_total (T (ℓ - 1) / 2) (M ℓ) with h | h
          · rw [min_eq_left h] at hu; linarith
          · rw [min_eq_right h] at hu; linarith
      exact (per_f n T hpos hhalf ℓ hℓ1 hℓn (x f) (hx f) hx1
        (fun h2 => hcomp ℓ h2 hℓn f hfΩ hfℓ)).le
    · push Not at hex
      have : ∀ i ∈ Finset.Icc 1 n, (if f ∉ S i then x f ^ 2 / T i ^ 2 else 0) = 0 := by
        intro i hi; simp [hex i hi]
      rw [Finset.sum_eq_zero this]; norm_num
  have h1 : ∑ i ∈ Finset.Icc 1 n, M i ^ 2 / T i ^ 2 ≤
      ∑ i ∈ Finset.Icc 1 n, (12 * ∑ f ∈ Ω, (if f ∉ S i then x f ^ 2 / T i ^ 2 else 0)
        + c * (1 / T i ^ 2)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_Icc.1 hi
    have hTp : 0 < T i ^ 2 := by have := hpos i hi'.1 hi'.2; positivity
    have e : ∑ f ∈ Ω, (if f ∉ S i then x f ^ 2 / T i ^ 2 else 0)
        = (∑ f ∈ Ω \ S i, x f ^ 2) / T i ^ 2 := by
      rw [Finset.sdiff_eq_filter, Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    rw [e, div_le_iff₀ hTp]
    have := hMbd i hi'.1 hi'.2
    have e2 : (12 * ((∑ f ∈ Ω \ S i, x f ^ 2) / T i ^ 2) + c * (1 / T i ^ 2)) * T i ^ 2
        = 12 * ∑ f ∈ Ω \ S i, x f ^ 2 + c := by
      have key : ∀ y : ℝ, y / T i ^ 2 * T i ^ 2 = y := fun y => div_mul_cancel₀ y hTp.ne'
      calc _ = 12 * ((∑ f ∈ Ω \ S i, x f ^ 2) / T i ^ 2 * T i ^ 2) + c * (1 / T i ^ 2 * T i ^ 2) := by ring
        _ = _ := by rw [key, key]; ring
    rw [e2]; exact this
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ f ∈ Ω, ∑ i ∈ Finset.Icc 1 n, (if f ∉ S i then x f ^ 2 / T i ^ 2 else 0)
      ≤ ∑ f ∈ Ω, (16 / 3 : ℝ) := Finset.sum_le_sum hf
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

lemma inv_sq_sum (n : ℕ) (T : ℕ → ℝ) (Tmin : ℝ) (hTmin : 0 < Tmin)
    (hpos : ∀ i, 1 ≤ i → i ≤ n → 0 < T i) (hge : ∀ i, 1 ≤ i → i ≤ n → Tmin ≤ T i)
    (hhalf : ∀ i, 1 ≤ i → i + 2 ≤ n → T (i + 1) ≤ T i / 2) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, 1 / T i ^ 2 ≤ 7 / 3 / Tmin ^ 2 := by
  have hT : ∀ i, 1 ≤ i → i ≤ n → 1 / T i ^ 2 ≤ 1 / Tmin ^ 2 := fun i h1 h2 =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hTmin.le (hge i h1 h2) 2)
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have := hT 1 le_rfl le_rfl
    have h0 : 0 < 1 / Tmin ^ 2 := by positivity
    calc _ ≤ 1 / Tmin ^ 2 := this
      _ ≤ 7 / 3 / Tmin ^ 2 := by
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hg := geo_sum (m + 1) T hpos hhalf m (by omega) le_rfl
    have hTm := hT (m + 1) (by omega) le_rfl
    have hTm' : 4 / 3 / T m ^ 2 ≤ 4 / 3 / Tmin ^ 2 := by
      have := hge m (by omega) (by omega)
      have := hpos m (by omega) (by omega)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hTmin.le (hge m (by omega) (by omega)) 2)
    have e : 7 / 3 / Tmin ^ 2 = 4 / 3 / Tmin ^ 2 + 1 / Tmin ^ 2 := by field_simp; norm_num
    rw [e]; linarith

/-! ### Part 4: loop invariants -/

section loop

variable {a d N : ℕ} (X : G a d → ℂ) (U : Fin N → G a d) (s : ℕ) (τ : ℝ)
  (loc : ℕ → Option (Finset (G a d)))

lemma step_inv (L : Option (Finset (G a d))) (S : Finset (G a d)) (T κtot : ℝ)
    (S' : Finset (G a d)) (T' κ' : ℝ)
    (h : loopStep X U s τ L (.running S T κtot) = .running S' T' κ') :
    ∃ Lnew, L = some Lnew ∧ S' = S ∪ Lnew ∧ Mval X U S' (Real.sqrt s * τ) ≠ 0 ∧ T ≠ τ / 2 ∧
      T' = max (τ / 2) (min (T / 2) (Mval X U S' (Real.sqrt s * τ))) := by
  unfold loopStep at h
  rcases L with _ | Lnew
  · simp only at h
    split_ifs at h
  · simp only at h
    split_ifs at h with h1 h2 h3 h4 h5
    simp only [LoopState.running.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    subst e1; subst e2
    exact ⟨Lnew, rfl, rfl, h4, h5, rfl⟩

lemma running_pred (m : ℕ) (h : (loopAt X U s τ loc (m + 1)).IsRunning) :
    (loopAt X U s τ loc m).IsRunning := by
  have e : loopAt X U s τ loc (m + 1) = loopStep X U s τ (loc (m + 1)) (loopAt X U s τ loc m) := rfl
  rw [e] at h
  cases hm : loopAt X U s τ loc m with
  | running S T κ => trivial
  | aborted => rw [hm] at h; simpa [loopStep, LoopState.IsRunning] using h
  | returned v => rw [hm] at h; simpa [loopStep, LoopState.IsRunning] using h
  | final S => rw [hm] at h; simpa [loopStep, LoopState.IsRunning] using h

lemma running_le (m : ℕ) (h : (loopAt X U s τ loc m).IsRunning) :
    ∀ j, j ≤ m → (loopAt X U s τ loc j).IsRunning := by
  intro j hj
  induction m, hj using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact ih (running_pred X U s τ loc m h)

lemma Mval_nonneg (hτ : 0 ≤ τ) (S : Finset (G a d)) : 0 ≤ Mval X U S (Real.sqrt s * τ) := by
  unfold Mval bls l2
  have := Real.sqrt_nonneg (∑ i, ‖zres X U S i‖ ^ 2)
  have := Real.sqrt_nonneg 255
  have := Real.sqrt_nonneg (s : ℝ)
  positivity

lemma bls_sq : bls ^ 2 = 255 / 4 := by
  unfold bls
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma one_le_bls : 1 ≤ bls := by
  unfold bls
  have : (2 : ℝ) ≤ Real.sqrt 255 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

lemma Mval_gt_half (hs : 1 ≤ s) (hτ : 0 ≤ τ) (S : Finset (G a d))
    (h : Mval X U S (Real.sqrt s * τ) ≠ 0) : τ / 2 < Mval X U S (Real.sqrt s * τ) := by
  have h0 := Mval_nonneg X U s τ hτ S
  rcases hτ.eq_or_lt with rfl | h1
  · simp only [zero_div]; exact lt_of_le_of_ne h0 (Ne.symm h)
  · have hs1 : (1 : ℝ) ≤ Real.sqrt s := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hs)
    have hb := one_le_bls
    have hl : 0 ≤ l2 (zres X U S) := Real.sqrt_nonneg _
    unfold Mval
    have hbs : 1 ≤ bls * Real.sqrt s := by nlinarith
    have := mul_le_mul_of_nonneg_right hbs h1.le
    nlinarith

lemma inv (hs : 1 ≤ s) (hτ : 0 ≤ τ) (m : ℕ)
    (hsucc : ∀ i, 1 ≤ i → i ≤ m → CallSucceeds X U s τ loc i) :
    ∀ S T κ, loopAt X U s τ loc m = .running S T κ →
      S ⊆ Omega X τ ∧ 0 < Mval X U S (Real.sqrt s * τ) ∧ 0 < T ∧ τ / 2 ≤ T ∧
        T ≤ Mval X U S (Real.sqrt s * τ) := by
  induction m with
  | zero =>
    intro S T κ h
    have h0 : loopAt X U s τ loc 0 = loopInit X U s τ := rfl
    rw [h0] at h
    unfold loopInit at h
    split_ifs at h with h1
    simp only [LoopState.running.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    subst e1; subst e2
    have hm := Mval_nonneg X U s τ hτ ∅
    have hp : 0 < Mval X U ∅ (Real.sqrt s * τ) := lt_of_le_of_ne hm (Ne.symm h1)
    exact ⟨Finset.empty_subset _, hp, hp, (Mval_gt_half X U s τ hs hτ ∅ h1).le, le_rfl⟩
  | succ m ih =>
    intro S' T' κ' h
    have hr : (loopAt X U s τ loc (m + 1)).IsRunning := by rw [h]; trivial
    have hrm := running_pred X U s τ loc m hr
    obtain ⟨S, T, κ, hm⟩ : ∃ S T κ, loopAt X U s τ loc m = .running S T κ := by
      cases hh : loopAt X U s τ loc m with
      | running S T κ => exact ⟨S, T, κ, rfl⟩
      | aborted => rw [hh] at hrm; exact hrm.elim
      | returned v => rw [hh] at hrm; exact hrm.elim
      | final S => rw [hh] at hrm; exact hrm.elim
    obtain ⟨hSΩ, hMp, hTp, hTm, hTM⟩ := ih (fun i h1 h2 => hsucc i h1 (by omega)) S T κ hm
    have e : loopAt X U s τ loc (m + 1) = loopStep X U s τ (loc (m + 1)) (loopAt X U s τ loc m) := rfl
    rw [e, hm] at h
    obtain ⟨Lnew, hL, hS', hM', hTne, hT'⟩ := step_inv X U s τ _ S T κ S' T' κ' h
    obtain ⟨L, hL2, -, hsound⟩ := hsucc (m + 1) (by omega) le_rfl
    have hLL : L = Lnew := by rw [hL] at hL2; exact (Option.some.inj hL2).symm
    subst hLL
    have hroundS : roundS X U s τ loc (m + 1) = S := by simp [roundS, hm, LoopState.supp]
    have hroundT : roundT X U s τ loc (m + 1) = T := by simp [roundT, hm, LoopState.thr]
    have hMpos' : 0 < Mval X U S' (Real.sqrt s * τ) :=
      lt_of_le_of_ne (Mval_nonneg X U s τ hτ S') (Ne.symm hM')
    have hMh := Mval_gt_half X U s τ hs hτ S' hM'
    refine ⟨?_, hMpos', ?_, ?_, ?_⟩
    · rw [hS']
      intro f hf
      rcases Finset.mem_union.1 hf with hf | hf
      · exact hSΩ hf
      · have := hsound f hf
        rw [hroundS, hroundT] at this
        by_cases hfS : f ∈ S
        · exact hSΩ hfS
        · simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and]
          simp [fit, hfS] at this
          linarith
    · rw [hT']; exact lt_of_lt_of_le (lt_min (by linarith) hMpos') (le_max_right _ _)
    · rw [hT']; exact le_max_left _ _
    · rw [hT']; exact max_le hMh.le (min_le_right _ _)

lemma exists_running {st : LoopState a d} (h : st.IsRunning) :
    ∃ S T κ, st = .running S T κ := by
  cases st with
  | running S T κ => exact ⟨S, T, κ, rfl⟩
  | aborted => exact h.elim
  | returned v => exact h.elim
  | final S => exact h.elim

lemma init_eq (S : Finset (G a d)) (T κ : ℝ)
    (h : loopAt X U s τ loc 0 = .running S T κ) :
    S = ∅ ∧ T = Mval X U ∅ (Real.sqrt s * τ) := by
  have h0 : loopAt X U s τ loc 0 = loopInit X U s τ := rfl
  rw [h0] at h
  unfold loopInit at h
  split_ifs at h
  simp only [LoopState.running.injEq] at h
  obtain ⟨e1, e2, e3⟩ := h
  exact ⟨e1.symm, e2.symm⟩

lemma rel (k : ℕ) (hr : (loopAt X U s τ loc (k + 1)).IsRunning) :
    ∃ L, loc (k + 1) = some L ∧
      roundS X U s τ loc (k + 1 + 1) = roundS X U s τ loc (k + 1) ∪ L ∧
      roundT X U s τ loc (k + 1 + 1) = max (τ / 2) (min (roundT X U s τ loc (k + 1) / 2)
        (Mval X U (roundS X U s τ loc (k + 1 + 1)) (Real.sqrt s * τ))) ∧
      roundT X U s τ loc (k + 1) ≠ τ / 2 := by
  have hrk := running_pred X U s τ loc k hr
  obtain ⟨S, T, κ, hk⟩ := exists_running hrk
  obtain ⟨S', T', κ', hk'⟩ := exists_running hr
  have e : loopAt X U s τ loc (k + 1) = loopStep X U s τ (loc (k + 1)) (loopAt X U s τ loc k) := rfl
  have h := hk'
  rw [e, hk] at h
  obtain ⟨Lnew, hL, hS', hM', hTne, hT'⟩ := step_inv X U s τ _ S T κ S' T' κ' h
  have r1 : roundS X U s τ loc (k + 1 + 1) = S' := by simp [roundS, hk', LoopState.supp]
  have r2 : roundS X U s τ loc (k + 1) = S := by simp [roundS, hk, LoopState.supp]
  have r3 : roundT X U s τ loc (k + 1 + 1) = T' := by simp [roundT, hk', LoopState.thr]
  have r4 : roundT X U s τ loc (k + 1) = T := by simp [roundT, hk, LoopState.thr]
  refine ⟨Lnew, hL, ?_, ?_, ?_⟩
  · rw [r1, r2, hS']
  · rw [r3, r4, r1, hT']
  · rw [r4]; exact hTne

lemma l2_restrict_sq (v : G a d → ℂ) (A : Finset (G a d)) :
    l2 (restrict v (↑A)) ^ 2 = ∑ f ∈ A, ‖v f‖ ^ 2 := by
  classical
  unfold l2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => f ∈ A)]
  have h1 : ∑ f ∈ Finset.univ.filter (fun f => f ∈ A), ‖restrict v (↑A) f‖ ^ 2 =
      ∑ f ∈ A, ‖v f‖ ^ 2 := by
    have : Finset.univ.filter (fun f => f ∈ A) = A := by ext; simp
    rw [this]
    refine Finset.sum_congr rfl fun f hf => ?_
    simp [restrict, hf]
  have h2 : ∑ f ∈ Finset.univ.filter (fun f => ¬ f ∈ A), ‖restrict v (↑A) f‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    have : f ∉ A := (Finset.mem_filter.1 hf).2
    simp [restrict, this]
  rw [h1, h2, add_zero]

lemma norm_le_l2 {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ l2 v := by
  unfold l2
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

end loop

end NonadaptiveSFT.Dev.Lemma16

namespace NonadaptiveSFT

open NonadaptiveSFT.Dev.Lemma16

theorem chk_lemma_16 (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (s : ℕ) (hs : 2 ≤ s)
    (hsN : s < 2 ^ (a * d)) (τ : ℝ) (hτ : 0 ≤ τ) (X : G a d → ℂ)
    (h33 : sigma (lexKey a d) s (hat X) ^ 2 ≤ s * τ ^ 2)
    (U : Fin (nls s) → G a d) (hU : LSGood X U s τ) (loc : ℕ → Option (Finset (G a d)))
    (n : ℕ) (hn : 1 ≤ n) (hreach : RoundReached X U s τ loc n)
    (hsucc : ∀ i, 1 ≤ i → i < n → CallSucceeds X U s τ loc i) :
    ((∀ i, 1 ≤ i → i < n → roundS X U s τ loc i ⊆ roundS X U s τ loc (i + 1)) ∧
      roundS X U s τ loc n ⊆ Omega X τ) ∧
    (0 < roundT X U s τ loc n ∧ τ / 2 ≤ roundT X U s τ loc n ∧
      roundT X U s τ loc n ≤ Mval X U (roundS X U s τ loc n) (Real.sqrt s * τ) ∧
      l2 (hat X - fit X U (roundS X U s τ loc n)) ≤
        Mval X U (roundS X U s τ loc n) (Real.sqrt s * τ)) ∧
    (∑ i ∈ Finset.Icc 1 n, roundKappa X U s τ loc i < 30838 * (s : ℝ) ∧
      30838 * (s : ℝ) < (Kbud s : ℝ)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrun : (loopAt X U s τ loc m).IsRunning := by simpa using hreach.2
  have hs1 : 1 ≤ s := by omega
  have hsucc' : ∀ i, 1 ≤ i → i ≤ m → CallSucceeds X U s τ loc i :=
    fun i h1 h2 => hsucc i h1 (by omega)
  -- per-round invariants
  have hI : ∀ i, 1 ≤ i → i ≤ m + 1 → roundS X U s τ loc i ⊆ Omega X τ ∧
      0 < Mval X U (roundS X U s τ loc i) (Real.sqrt s * τ) ∧ 0 < roundT X U s τ loc i ∧
      τ / 2 ≤ roundT X U s τ loc i ∧
      roundT X U s τ loc i ≤ Mval X U (roundS X U s τ loc i) (Real.sqrt s * τ) := by
    intro i h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hrj := running_le X U s τ loc m hrun j (by omega)
    obtain ⟨S, T, κ, hj⟩ := exists_running hrj
    have := inv X U s τ loc hs1 hτ j (fun i h1 h2 => hsucc' i h1 (by omega)) S T κ hj
    have r1 : roundS X U s τ loc (j + 1) = S := by simp [roundS, hj, LoopState.supp]
    have r2 : roundT X U s τ loc (j + 1) = T := by simp [roundT, hj, LoopState.thr]
    rw [r1, r2]; exact this
  -- one-step relations
  have hrel : ∀ j, 1 ≤ j → j + 1 ≤ m + 1 → ∃ L, loc j = some L ∧
      roundS X U s τ loc (j + 1) = roundS X U s τ loc j ∪ L ∧
      roundT X U s τ loc (j + 1) = max (τ / 2) (min (roundT X U s τ loc j / 2)
        (Mval X U (roundS X U s τ loc (j + 1)) (Real.sqrt s * τ))) ∧
      roundT X U s τ loc j ≠ τ / 2 := by
    intro j h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact rel X U s τ loc k (running_le X U s τ loc m hrun (k + 1) (by omega))
  have hmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m + 1 →
      roundS X U s τ loc i ⊆ roundS X U s τ loc j := by
    intro i j h1 h2
    induction j, h2 using Nat.le_induction with
    | base => intro _; exact Finset.Subset.refl _
    | succ j hj ih =>
      intro h3
      obtain ⟨L, -, hS, -, -⟩ := hrel j (by omega) h3
      exact (ih (by omega)).trans (hS ▸ Finset.subset_union_left)
  -- LSGood consequences
  have hLS : ∀ i, 1 ≤ i → i ≤ m + 1 →
      l2 (hat X - fit X U (roundS X U s τ loc i)) ≤
        Mval X U (roundS X U s τ loc i) (Real.sqrt s * τ) ∧
      Mval X U (roundS X U s τ loc i) (Real.sqrt s * τ) ^ 2 ≤
        12 * ∑ f ∈ Omega X τ \ roundS X U s τ loc i, ‖hat X f‖ ^ 2 +
          50 * bls ^ 2 * (Real.sqrt s * τ) ^ 2 := by
    intro i h1 h2
    obtain ⟨hsub, -⟩ := hI i h1 h2
    obtain ⟨-, -, -, h29, hMsq⟩ := hU _ hsub
    refine ⟨h29, ?_⟩
    rw [l2_restrict_sq] at hMsq
    exact hMsq
  have hhalf : ∀ i, 1 ≤ i → i + 2 ≤ m + 1 →
      roundT X U s τ loc (i + 1) ≤ roundT X U s τ loc i / 2 := by
    intro i h1 h2
    obtain ⟨L1, -, -, hT1, -⟩ := hrel i h1 (by omega)
    obtain ⟨L2, -, -, -, hne⟩ := hrel (i + 1) (by omega) (by omega)
    have hge := (hI (i + 1) (by omega) (by omega)).2.2.2.1
    have hlt : τ / 2 < roundT X U s τ loc (i + 1) := lt_of_le_of_ne hge (Ne.symm hne)
    by_contra hcon
    push Not at hcon
    have : max (τ / 2) (min (roundT X U s τ loc i / 2)
        (Mval X U (roundS X U s τ loc (i + 1)) (Real.sqrt s * τ))) <
        roundT X U s τ loc (i + 1) :=
      max_lt hlt (lt_of_le_of_lt (min_le_left _ _) hcon)
    rw [← hT1] at this
    exact lt_irrefl _ this
  have hxM : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ f ∈ Omega X τ, f ∉ roundS X U s τ loc i →
      ‖hat X f‖ ≤ Mval X U (roundS X U s τ loc i) (Real.sqrt s * τ) := by
    intro i h1 h2 f _ hf
    refine le_trans ?_ (hLS i h1 h2).1
    have := norm_le_l2 (hat X - fit X U (roundS X U s τ loc i)) f
    simpa [fit, hf] using this
  have hT1 : Mval X U (roundS X U s τ loc 1) (Real.sqrt s * τ) = roundT X U s τ loc 1 := by
    obtain ⟨S, T, κ, hj⟩ := exists_running (running_le X U s τ loc m hrun 0 (by omega))
    obtain ⟨e1, e2⟩ := init_eq X U s τ loc S T κ hj
    have r1 : roundS X U s τ loc 1 = S := by simp [roundS, hj, LoopState.supp]
    have r2 : roundT X U s τ loc 1 = T := by simp [roundT, hj, LoopState.thr]
    rw [r1, r2, e1, e2]
  have hcomp : ∀ i, 2 ≤ i → i ≤ m + 1 → ∀ f ∈ Omega X τ, f ∉ roundS X U s τ loc i →
      ‖hat X f‖ < roundT X U s τ loc (i - 1) := by
    intro i h1 h2 f _ hf
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨L, hL, hS, -, -⟩ := hrel j (by omega) h2
    obtain ⟨L', hL', hcmp, -⟩ := hsucc j (by omega) (by omega)
    have hLL : L' = L := by rw [hL] at hL'; exact (Option.some.inj hL').symm
    subst hLL
    rw [hS] at hf
    have hfS : f ∉ roundS X U s τ loc j := fun h => hf (Finset.mem_union_left _ h)
    have hfL : f ∉ L' := fun h => hf (Finset.mem_union_right _ h)
    have := mt (hcmp f) hfL
    push Not at this
    simp only [Nat.add_sub_cancel]
    simpa [fit, hfS] using this
  have hupd : ∀ i, 2 ≤ i → i ≤ m + 1 →
      min (roundT X U s τ loc (i - 1) / 2) (Mval X U (roundS X U s τ loc i) (Real.sqrt s * τ)) ≤
        roundT X U s τ loc i := by
    intro i h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨L, -, -, hT, -⟩ := hrel j (by omega) h2
    simp only [Nat.add_sub_cancel]
    rw [hT]; exact le_max_right _ _
  have hk := kappa_sum (Omega X τ) (fun f => ‖hat X f‖) (fun f => norm_nonneg _) (m + 1)
    (roundS X U s τ loc) (roundT X U s τ loc)
    (fun i => Mval X U (roundS X U s τ loc i) (Real.sqrt s * τ))
    (50 * bls ^ 2 * (Real.sqrt s * τ) ^ 2) hmono
    (fun i h1 h2 => (hI i h1 h2).2.2.1)
    hhalf (fun i h1 h2 => (hI i h1 h2).2.1) hxM (by omega) hT1 hcomp hupd
    (fun i h1 h2 => (hLS i h1 h2).2)
  have hΩ := card_Omega a d s hs hsN τ hτ X h33
  have hIn := hI (m + 1) (by omega) le_rfl
  refine ⟨⟨?_, hIn.1⟩, ⟨hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2, (hLS (m + 1) (by omega) le_rfl).1⟩,
    ?_, ?_⟩
  · intro i h1 h2
    obtain ⟨L, -, hS, -, -⟩ := hrel i h1 (by omega)
    rw [hS]; exact Finset.subset_union_left
  · have hκ : ∑ i ∈ Finset.Icc 1 (m + 1), roundKappa X U s τ loc i =
        ∑ i ∈ Finset.Icc 1 (m + 1), Mval X U (roundS X U s τ loc i) (Real.sqrt s * τ) ^ 2 /
          roundT X U s τ loc i ^ 2 := rfl
    rw [hκ]
    have hsq : (Real.sqrt s * τ) ^ 2 = s * τ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    rcases hτ.eq_or_lt with h0 | hpos
    · have hc : 50 * bls ^ 2 * (Real.sqrt s * τ) ^ 2 = 0 := by rw [← h0]; simp
      rw [hc, zero_mul, add_zero] at hk
      linarith
    · have hinv := inv_sq_sum (m + 1) (roundT X U s τ loc) (τ / 2) (by positivity)
        (fun i h1 h2 => (hI i h1 h2).2.2.1) (fun i h1 h2 => (hI i h1 h2).2.2.2.1) hhalf
        (by omega)
      have hcn : 0 ≤ 50 * bls ^ 2 * (Real.sqrt s * τ) ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hinv hcn
      have hval : 50 * bls ^ 2 * (Real.sqrt s * τ) ^ 2 * (7 / 3 / (τ / 2) ^ 2) = 29750 * s := by
        rw [bls_sq, hsq]; field_simp; ring
      rw [hval] at h2
      linarith
  · simp only [Kbud]; push_cast
    have : (0:ℝ) < s := by positivity
    linarith

end NonadaptiveSFT
end

section
open scoped BigOperators

namespace NonadaptiveSFT.Dev.Cor17

open NonadaptiveSFT NonadaptiveSFT.Dev.Lemma16

section loop

variable {a d N : ℕ} (X : G a d → ℂ) (U : Fin N → G a d) (s : ℕ) (τ : ℝ)
  (loc : ℕ → Option (Finset (G a d)))

lemma step_run (L : Option (Finset (G a d))) (S : Finset (G a d)) (T κtot : ℝ)
    (S' : Finset (G a d)) (T' κ' : ℝ)
    (h : loopStep X U s τ L (.running S T κtot) = .running S' T' κ') :
    ¬ (Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2 < 1 ∨ T < τ / 2 ∨
      (Kbud s : ℝ) < κtot + Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2) ∧
    κ' = κtot + Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2 := by
  unfold loopStep at h
  rcases L with _ | Lnew
  · simp only at h
    split_ifs at h
  · simp only at h
    split_ifs at h with h1 h2 h3 h4 h5
    simp only [LoopState.running.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    exact ⟨h1, e3.symm⟩

lemma tot_eq (m : ℕ) (h : (loopAt X U s τ loc m).IsRunning) :
    (loopAt X U s τ loc m).tot = ∑ i ∈ Finset.Icc 1 m, roundKappa X U s τ loc i := by
  induction m with
  | zero =>
    obtain ⟨S, T, κ, hk⟩ := exists_running h
    have h0 : loopAt X U s τ loc 0 = loopInit X U s τ := rfl
    rw [h0] at hk ⊢
    unfold loopInit at hk ⊢
    split_ifs at hk ⊢
    simp [LoopState.tot]
  | succ k ih =>
    have hrk := running_pred X U s τ loc k h
    obtain ⟨S, T, κ, hk⟩ := exists_running hrk
    obtain ⟨S', T', κ', hk'⟩ := exists_running h
    have e : loopAt X U s τ loc (k + 1) = loopStep X U s τ (loc (k + 1)) (loopAt X U s τ loc k) := rfl
    have h2 := hk'
    rw [e, hk] at h2
    obtain ⟨-, hκ'⟩ := step_run X U s τ _ S T κ S' T' κ' h2
    rw [Finset.sum_Icc_succ_top (by omega), ← ih hrk]
    have r1 : roundS X U s τ loc (k + 1) = S := by simp [roundS, hk, LoopState.supp]
    have r2 : roundT X U s τ loc (k + 1) = T := by simp [roundT, hk, LoopState.thr]
    have r3 : roundKappa X U s τ loc (k + 1) = Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2 := by
      simp only [roundKappa, r1, r2]
    rw [r3, hk', hk]
    simp only [LoopState.tot]
    rw [hκ']

lemma succ_of_running (hall : ∀ i, CallMade X U s τ loc i → CallSucceeds X U s τ loc i)
    (m : ℕ) (h : (loopAt X U s τ loc m).IsRunning) :
    ∀ i, 1 ≤ i → i ≤ m → CallSucceeds X U s τ loc i := by
  intro i h1 h2
  apply hall
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hri := running_le X U s τ loc m h (j + 1) h2
  have hrj := running_pred X U s τ loc j hri
  obtain ⟨S, T, κ, hk⟩ := exists_running hrj
  obtain ⟨S', T', κ', hk'⟩ := exists_running hri
  have e : loopAt X U s τ loc (j + 1) = loopStep X U s τ (loc (j + 1)) (loopAt X U s τ loc j) := rfl
  have h3 := hk'
  rw [e, hk] at h3
  obtain ⟨hc, -⟩ := step_run X U s τ _ S T κ S' T' κ' h3
  refine ⟨⟨h1, by simpa using hrj⟩, ?_⟩
  have r1 : roundS X U s τ loc (j + 1) = S := by simp [roundS, hk, LoopState.supp]
  have r2 : roundT X U s τ loc (j + 1) = T := by simp [roundT, hk, LoopState.thr]
  have r3 : roundKappa X U s τ loc (j + 1) = Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2 := by
    simp only [roundKappa, r1, r2]
  rw [r3, r2]
  simpa [hk, LoopState.tot] using hc

lemma Mval_pos (hs : 1 ≤ s) (hτ : 0 < τ) (S : Finset (G a d)) :
    0 < Mval X U S (Real.sqrt s * τ) := by
  unfold Mval
  have hl : 0 ≤ l2 (zres X U S) := Real.sqrt_nonneg _
  have hb := one_le_bls
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hs)
  have : 0 < bls * (Real.sqrt s * τ) := by positivity
  linarith

lemma l2_eq_zero {ι : Type*} [Fintype ι] (v : ι → ℂ) (h : l2 v ≤ 0) : v = 0 := by
  funext i
  have := norm_le_l2 v i
  have : ‖v i‖ = 0 := le_antisymm (this.trans h) (norm_nonneg _)
  simpa using this

end loop

end NonadaptiveSFT.Dev.Cor17

namespace NonadaptiveSFT

open NonadaptiveSFT.Dev.Lemma16 NonadaptiveSFT.Dev.Cor17

theorem chk_corollary_17 (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (s : ℕ) (hs : 2 ≤ s)
    (hsN : s < 2 ^ (a * d)) (τ : ℝ) (hτ : 0 ≤ τ) (X : G a d → ℂ)
    (h33 : sigma (lexKey a d) s (hat X) ^ 2 ≤ s * τ ^ 2)
    (U : Fin (nls s) → G a d) (hU : LSGood X U s τ) (loc : ℕ → Option (Finset (G a d)))
    (hall : ∀ i, CallMade X U s τ loc i → CallSucceeds X U s τ loc i) :
    ∃ n : ℕ, (n : ℝ) < 30838 * (s : ℝ) ∧
      (0 < τ → ∃ S : Finset (G a d), loopAt X U s τ loc n = .final S ∧ S ⊆ Omega X τ ∧
        ∀ f, τ / 2 ≤ ‖hat X f‖ → f ∈ S) ∧
      (τ = 0 → loopAt X U s τ loc n = .returned (hat X)) := by
  classical
  have hs1 : 1 ≤ s := by omega
  have hsr : (0 : ℝ) < s := by positivity
  -- Lemma 16 applied at a reached round
  have L16 : ∀ n, 1 ≤ n → (loopAt X U s τ loc (n - 1)).IsRunning →
      ((∀ i, 1 ≤ i → i < n → roundS X U s τ loc i ⊆ roundS X U s τ loc (i + 1)) ∧
        roundS X U s τ loc n ⊆ Omega X τ) ∧
      (0 < roundT X U s τ loc n ∧ τ / 2 ≤ roundT X U s τ loc n ∧
        roundT X U s τ loc n ≤ Mval X U (roundS X U s τ loc n) (Real.sqrt s * τ) ∧
        l2 (hat X - fit X U (roundS X U s τ loc n)) ≤
          Mval X U (roundS X U s τ loc n) (Real.sqrt s * τ)) ∧
      (∑ i ∈ Finset.Icc 1 n, roundKappa X U s τ loc i < 30838 * (s : ℝ) ∧
        30838 * (s : ℝ) < (Kbud s : ℝ)) := by
    intro n hn hrun
    refine chk_lemma_16 a d ha hd s hs hsN τ hτ X h33 U hU loc n hn ⟨hn, hrun⟩ ?_
    intro i h1 h2
    exact succ_of_running X U s τ loc hall (n - 1) hrun i h1 (by omega)
  -- kappa_i ≥ 1 at reached rounds
  have kap1 : ∀ n, 1 ≤ n → (loopAt X U s τ loc (n - 1)).IsRunning →
      0 < Mval X U (roundS X U s τ loc n) (Real.sqrt s * τ) ∧
      1 ≤ roundKappa X U s τ loc n := by
    intro n hn hrun
    obtain ⟨-, ⟨hTp, -, hTM, -⟩, -⟩ := L16 n hn hrun
    have hMp : 0 < Mval X U (roundS X U s τ loc n) (Real.sqrt s * τ) := lt_of_lt_of_le hTp hTM
    refine ⟨hMp, ?_⟩
    unfold roundKappa
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  -- a running state forces fewer than 30838 s rounds
  have run_bound : ∀ m, (loopAt X U s τ loc m).IsRunning → (m : ℝ) < 30838 * s := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [Nat.cast_zero]; positivity
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨-, -, hsum, -⟩ := L16 (k + 1) hm0 (by simpa using running_pred X U s τ loc k hm)
      have hge : ∀ i ∈ Finset.Icc 1 (k + 1), (1 : ℝ) ≤ roundKappa X U s τ loc i := by
        intro i hi
        have hi' := Finset.mem_Icc.1 hi
        exact (kap1 i hi'.1 (running_le X U s τ loc (k + 1) hm (i - 1) (by omega))).2
      have := Finset.card_nsmul_le_sum _ _ _ hge
      simp only [Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel] at this
      linarith
  have hex : ∃ m, ¬ (loopAt X U s τ loc m).IsRunning := by
    by_contra hc
    push Not at hc
    have := run_bound (30838 * s) (hc _)
    push_cast at this
    linarith
  obtain ⟨m, hm, hmin⟩ : ∃ m, ¬ (loopAt X U s τ loc m).IsRunning ∧
      ∀ j, j < m → (loopAt X U s τ loc j).IsRunning :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => by
      have := Nat.find_min hex hj
      simpa using this⟩
  have hsig : Real.sqrt s * τ = Real.sqrt s * τ := rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · -- terminal at step 1
    have h0 : loopAt X U s τ loc 0 = loopInit X U s τ := rfl
    refine ⟨0, by simp only [Nat.cast_zero]; positivity, ?_, ?_⟩
    · intro hτp
      exfalso
      apply hm
      rw [h0]
      unfold loopInit
      rw [if_neg (Mval_pos X U s τ hs1 hτp ∅).ne']
      trivial
    · intro hτ0
      rw [h0]
      unfold loopInit
      by_cases hM : Mval X U ∅ (Real.sqrt s * τ) = 0
      · rw [if_pos hM]
        have := (hU ∅ (Finset.empty_subset _)).2.2.2.1
        rw [hM] at this
        have hz := l2_eq_zero _ this
        have hf : fit X U ∅ = 0 := by funext f; simp [fit]
        rw [hf] at hz
        simp only [sub_zero] at hz
        rw [hz]
      · exfalso; apply hm; rw [h0]; unfold loopInit; rw [if_neg hM]; trivial
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hrk : (loopAt X U s τ loc k).IsRunning := hmin k (by omega)
    have hrk' : (loopAt X U s τ loc (k + 1 - 1)).IsRunning := by simpa using hrk
    obtain ⟨S, T, κ, hk⟩ := exists_running hrk
    have rS : roundS X U s τ loc (k + 1) = S := by simp [roundS, hk, LoopState.supp]
    have rT : roundT X U s τ loc (k + 1) = T := by simp [roundT, hk, LoopState.thr]
    obtain ⟨⟨-, hSΩ⟩, ⟨hTp, hTm, hTM, -⟩, hsum, hK⟩ := L16 (k + 1) (by omega) hrk'
    obtain ⟨hMp, hκ1⟩ := kap1 (k + 1) (by omega) hrk'
    rw [rS] at hSΩ hMp
    rw [rT] at hTp hTm
    rw [rS, rT] at hTM
    have rK : roundKappa X U s τ loc (k + 1) = Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2 := by
      simp only [roundKappa, rS, rT]
    -- running_le ensures tot
    have htot := tot_eq X U s τ loc k hrk
    rw [hk] at htot
    simp only [LoopState.tot] at htot
    have hκnn : 0 ≤ roundKappa X U s τ loc (k + 1) := by linarith
    have hs2 : κ + roundKappa X U s τ loc (k + 1) =
        ∑ i ∈ Finset.Icc 1 (k + 1), roundKappa X U s τ loc i := by
      rw [Finset.sum_Icc_succ_top (by omega), htot]
    have hchk : ¬ (Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2 < 1 ∨ T < τ / 2 ∨
        (Kbud s : ℝ) < κ + Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2) := by
      rw [← rK]
      push Not
      refine ⟨by linarith, hTm, ?_⟩
      rw [hs2]
      exact (hsum.trans hK).le
    have hcall : CallMade X U s τ loc (k + 1) := by
      refine ⟨⟨by omega, hrk'⟩, ?_⟩
      rw [rK, rT]
      simp only [Nat.add_sub_cancel, hk, LoopState.tot]
      exact hchk
    obtain ⟨L, hL, hcomp, hsound⟩ := hall (k + 1) hcall
    rw [rS, rT] at hcomp hsound
    have hS'Ω : S ∪ L ⊆ Omega X τ := by
      intro f hf
      rcases Finset.mem_union.1 hf with hf | hf
      · exact hSΩ hf
      · have := hsound f hf
        by_cases hfS : f ∈ S
        · exact hSΩ hfS
        · simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and]
          simp [fit, hfS] at this
          linarith
    have hcard : (S ∪ L).card < 17 * s := by
      have h1 := Finset.card_le_card hS'Ω
      have h2 := card_Omega a d s hs hsN τ hτ X h33
      have : ((S ∪ L).card : ℝ) < 17 * s := lt_of_le_of_lt (by exact_mod_cast h1) h2
      exact_mod_cast this
    have hdet := (hU _ hS'Ω).1
    have hM'le := (hU _ hS'Ω).2.2.2.1
    have e : loopAt X U s τ loc (k + 1) = loopStep X U s τ (loc (k + 1)) (loopAt X U s τ loc k) := rfl
    have hbound : ((k + 1 : ℕ) : ℝ) < 30838 * s := by
      have hge : ∀ i ∈ Finset.Icc 1 (k + 1), (1 : ℝ) ≤ roundKappa X U s τ loc i := by
        intro i hi
        have hi' := Finset.mem_Icc.1 hi
        exact (kap1 i hi'.1 (running_le X U s τ loc k hrk (i - 1) (by omega))).2
      have := Finset.card_nsmul_le_sum _ _ _ hge
      simp only [Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel] at this
      linarith [hsum]
    have hstep : loopAt X U s τ loc (k + 1) =
        if Mval X U (S ∪ L) (Real.sqrt s * τ) = 0 then LoopState.returned (fit X U (S ∪ L))
        else if T = τ / 2 then LoopState.final (S ∪ L)
        else LoopState.running (S ∪ L)
          (max (τ / 2) (min (T / 2) (Mval X U (S ∪ L) (Real.sqrt s * τ))))
          (κ + Mval X U S (Real.sqrt s * τ) ^ 2 / T ^ 2) := by
      rw [e, hk, hL]
      simp only [loopStep]
      rw [if_neg hchk, if_neg (not_le.2 hcard), if_neg hdet]
    have hcompl : T = τ / 2 → ∀ f, τ / 2 ≤ ‖hat X f‖ → f ∈ S ∪ L := by
      intro hT f hf
      by_cases hfS : f ∈ S
      · exact Finset.mem_union_left _ hfS
      · apply Finset.mem_union_right
        apply hcomp
        have : fit X U S f = 0 := by simp [fit, hfS]
        simp only [Pi.sub_apply, this, sub_zero]
        rw [hT]; exact hf
    by_cases hM : Mval X U (S ∪ L) (Real.sqrt s * τ) = 0
    · rw [if_pos hM] at hstep
      refine ⟨k + 1, hbound, ?_, ?_⟩
      · intro hτp
        exact absurd hM (Mval_pos X U s τ hs1 hτp _).ne'
      · intro hτ0
        rw [hstep]
        rw [hM] at hM'le
        have hz := l2_eq_zero _ hM'le
        have : fit X U (S ∪ L) = hat X := by
          funext f
          have := congrFun hz f
          simp only [Pi.sub_apply, Pi.zero_apply] at this
          exact (sub_eq_zero.1 this).symm
        rw [this]
    · by_cases hT : T = τ / 2
      · rw [if_neg hM, if_pos hT] at hstep
        refine ⟨k + 1, hbound, ?_, ?_⟩
        · intro hτp
          exact ⟨S ∪ L, hstep, hS'Ω, hcompl hT⟩
        · intro hτ0
          exfalso
          rw [hτ0] at hT
          simp at hT
          linarith
      · rw [if_neg hM, if_neg hT] at hstep
        exact absurd (by rw [hstep]; trivial) hm
end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_corollary_17 := @NonadaptiveSFT.chk_corollary_17
