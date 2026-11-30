-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.blocks_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:42.03382+00:00
-- url     : https://prove2.me/submissions/68d5fffc-c81d-4eee-af06-93d8c7badf8a

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
import Theorems.hex_f8.hex_bf.Thm_RecoveryStorage3SUM_Sampler_coinLaw_run

set_option autoImplicit false

namespace RS3_F3B

open MatroidSensOracle RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant MeasureTheory

section
variable {ι : Type} [DecidableEq ι] (len : ι → ℕ) (code : ι → ℕ)

def off : List ι → ι → ℕ
  | [], _ => 0
  | y :: ys, x => if x = y then 0 else len y + off ys x

def tot : List ι → ℕ
  | [] => 0
  | y :: ys => len y + tot ys

def dec : List ι → ℕ → ℕ
  | [], k => k
  | y :: ys, k => if k < len y then Nat.pair (code y) k else dec ys (k - len y)

lemma off_lt (l : List ι) {x : ι} (hx : x ∈ l) {t : ℕ} (ht : t < len x) :
    off len l x + t < tot len l := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [off, tot]
    by_cases h : x = y
    · subst h; simp; omega
    · rw [if_neg h]
      have := ih (by simpa [h] using hx)
      omega

lemma dec_off (l : List ι) {x : ι} (hx : x ∈ l) {t : ℕ} (ht : t < len x) :
    dec len code l (off len l x + t) = Nat.pair (code x) t := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : x = y
    · subst h; simp [off, dec, ht]
    · have e : off len (y :: ys) x = len y + off len ys x := by simp [off, h]
      rw [e]
      simp only [dec]
      rw [if_neg (by omega), show len y + off len ys x + t - len y = off len ys x + t by omega]
      exact ih (by simpa [h] using hx)

omit [DecidableEq ι] in
lemma dec_mem (l : List ι) {k : ℕ} (hk : k < tot len l) :
    ∃ z ∈ l, ∃ t, dec len code l k = Nat.pair (code z) t := by
  induction l generalizing k with
  | nil => simp [tot] at hk
  | cons y ys ih =>
    simp only [dec, tot] at hk ⊢
    split_ifs with h
    · exact ⟨y, by simp, k, rfl⟩
    · obtain ⟨z, hz, t, ht⟩ := ih (k := k - len y) (by omega)
      exact ⟨z, by simp [hz], t, ht⟩

omit [DecidableEq ι] in
lemma dec_inj (l : List ι) (hl : l.Nodup) (hcode : Function.Injective code) {k k' : ℕ}
    (hk : k < tot len l) (hk' : k' < tot len l) (h : dec len code l k = dec len code l k') :
    k = k' := by
  induction l generalizing k k' with
  | nil => simp [tot] at hk
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    simp only [dec, tot] at hk hk' h
    split_ifs at h with h1 h2 h2
    · exact (Nat.pair_eq_pair.mp h).2
    · exfalso
      obtain ⟨z, hz, t, ht⟩ := dec_mem len code ys (k := k' - len y) (by omega)
      rw [ht] at h
      have := hcode (Nat.pair_eq_pair.mp h).1
      subst this; exact hl.1 hz
    · exfalso
      obtain ⟨z, hz, t, ht⟩ := dec_mem len code ys (k := k - len y) (by omega)
      rw [ht] at h
      have := hcode (Nat.pair_eq_pair.mp h).1
      subst this; exact hl.1 hz
    · have := ih hl.2 (k := k - len y) (k' := k' - len y) (by omega) (by omega) h
      omega

noncomputable def phi (l : List ι) (k : ℕ) : ℕ :=
  if k < tot len l then dec len code l k else (Finset.range (tot len l)).sup (dec len code l) + 1 + k

omit [DecidableEq ι] in
lemma phi_inj (l : List ι) (hl : l.Nodup) (hcode : Function.Injective code) :
    Function.Injective (phi len code l) := by
  intro k k' h
  have hle : ∀ j, j < tot len l → dec len code l j ≤ (Finset.range (tot len l)).sup (dec len code l) :=
    fun j hj => Finset.le_sup (f := dec len code l) (Finset.mem_range.mpr hj)
  unfold phi at h
  split_ifs at h with h1 h2 h2
  · exact dec_inj len code l hl hcode h1 h2 h
  · have := hle k h1; omega
  · have := hle k' h2; omega
  · omega

lemma run_blocks (P : ι → ℕ) (l : List ι) (ω : Coins) (c : ℕ) :
    ((blocksS len P l).run ω c).1 = fun x t =>
      if x ∈ l ∧ t < len x then draw (ω (c + off len l x + t)) (P x) else 0 := by
  induction l generalizing c with
  | nil => funext x t; simp [blocksS, Sampler.run]
  | cons y ys ih =>
    show (Sampler.run ((Sampler.uniformVec (len y) (P y)).bind fun v => (blocksS len P ys).map fun dr =>
        Function.update dr y fun t => if h : t < len y then v ⟨t, h⟩ else 0) ω c).1 = _
    rw [Sampler.run_bind, Sampler.run_map, Sampler.uniformVec_run]
    simp only
    rw [ih]
    funext x t
    by_cases h : x = y
    · subst h
      simp only [Function.update_self, off, if_true, List.mem_cons, true_or, true_and]
      split_ifs <;> simp
    · rw [Function.update_of_ne h]
      simp only [off, List.mem_cons, h, false_or, ↓reduceIte]
      split_ifs <;> first | rfl | (congr 2; omega)

lemma comp_preserve (φ : ℕ → ℕ) (hφ : Function.Injective φ) (B : Set Coins) (hB : MeasurableSet B) :
    coinLaw ((fun ω : Coins => ω ∘ φ) ⁻¹' B) = coinLaw B := by
  have hm : Measurable (fun ω : Coins => ω ∘ φ) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (φ i)
  have hmap : coinLaw.map (fun ω : Coins => ω ∘ φ) = coinLaw := by
    unfold coinLaw
    refine Measure.eq_infinitePi _ (fun s t ht => ?_)
    have hpre : (fun ω : Coins => ω ∘ φ) ⁻¹' Set.pi (↑s) t =
        Set.pi (↑(s.image φ)) (fun j => t (Function.invFun φ j)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.coe_image, Set.mem_image,
        Function.comp]
      constructor
      · rintro h j ⟨i, hi, rfl⟩
        rw [Function.leftInverse_invFun hφ i]; exact h i hi
      · intro h i hi
        have := h (φ i) ⟨i, hi, rfl⟩
        rwa [Function.leftInverse_invFun hφ i] at this
    rw [Measure.map_apply hm (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i), hpre,
      Measure.infinitePi_pi (μ := fun _ : ℕ => (volume : Measure unitInterval))
        (mt := fun j _ => ht _),
      Finset.prod_image (fun a _ b _ h => hφ h)]
    simp only [Function.leftInverse_invFun hφ _]
  rw [← Measure.map_apply hm hB, hmap]

end

end RS3_F3B

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Variant

theorem solution {ι : Type} [DecidableEq ι] (len P : ι → ℕ) (code : ι → ℕ)
    (hcode : Function.Injective code) (order : List ι) (hord : order.Nodup)
    (E : (ι → ℕ → ℕ) → Prop) :
    (blocksS len P order).prob E =
      (coinLaw {ω : Coins | E fun x t =>
        if x ∈ order ∧ t < len x then draw (ω (Nat.pair (code x) t)) (P x) else 0}).toReal := by
  obtain ⟨hmeas, hlaw⟩ := RecoveryStorage3SUM.Sampler.coinLaw_run (blocksS len P order) E 0
  set φ := RS3_F3B.phi len code order
  have hset : {ω : Coins | E fun x t =>
        if x ∈ order ∧ t < len x then draw (ω (Nat.pair (code x) t)) (P x) else 0} =
      (fun ω : Coins => ω ∘ φ) ⁻¹' {ω : Coins | E ((blocksS len P order).run ω 0).1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [RS3_F3B.run_blocks]
    have : (fun x t => if x ∈ order ∧ t < len x then draw (ω (Nat.pair (code x) t)) (P x) else 0) =
        (fun x t => if x ∈ order ∧ t < len x then draw ((ω ∘ φ) (0 + RS3_F3B.off len order x + t)) (P x)
          else 0) := by
      funext x t
      split_ifs with h
      · simp only [Function.comp, φ, RS3_F3B.phi, zero_add,
          if_pos (RS3_F3B.off_lt len order h.1 h.2), RS3_F3B.dec_off len code order h.1 h.2]
      · rfl
    rw [this]
  rw [hset, RS3_F3B.comp_preserve φ (RS3_F3B.phi_inj len code order hord hcode) _ hmeas, hlaw,
    ENNReal.toReal_ofReal (Sampler.prob_nonneg _ _)]
