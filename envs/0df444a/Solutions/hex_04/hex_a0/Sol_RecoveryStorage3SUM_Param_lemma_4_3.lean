-- Prove2me | solution 1 for RecoveryStorage3SUM.Param.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:31.298288+00:00
-- url     : https://prove2.me/submissions/6057742c-5c37-492a-8be3-38c686f3c5e2

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param
import Theorems.hex_a3.hex_f1.Thm_RecoveryStorage3SUM_Adaptive_lemma_2_2
import Theorems.hex_8e.hex_1f.Thm_RecoveryStorage3SUM_Adaptive_balanced_pair_prob

set_option autoImplicit false

namespace RS3_PA_lemma_4_3
open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param

noncomputable def pidx {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (a : ℤ) : Option (Fin L) :=
  if h : a ∈ A then some (π ⟨a, h⟩) else none

def U (A B R : Finset ℤ) : Finset (ℤ × ℤ) := (A ×ˢ B).filter fun x => x.1 + x.2 ∉ markedSet R B

lemma pidx_of_mem {A : Finset ℤ} {L : ℕ} (π : A → Fin L) {a : ℤ} (h : a ∈ A) :
    pidx π a = some (π ⟨a, h⟩) := dif_pos h

lemma mem_part_iff {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) (a : ℤ) :
    a ∈ part π i ↔ pidx π a = some i := by
  unfold part pidx
  constructor
  · intro h
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [x.2, hx]
  · intro h
    split_ifs at h with ha
    · simp only [Option.some.injEq] at h
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨⟨a, ha⟩, h, rfl⟩

lemma unmarkedClass_eq {A : Finset ℤ} {L : ℕ} (B R : Finset ℤ) (π : A → Fin L) (i : Fin L)
    (p r : ℕ) :
    unmarkedClass (part π i) B R p r =
      (U A B R).filter (fun x => pidx π x.1 = some i ∧ residue p (x.1 + x.2) = r) := by
  ext x
  simp only [unmarkedClass, U, Finset.mem_filter, Finset.mem_product, mem_part_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hA : x.1 ∈ A := by
      unfold pidx at h1
      split_ifs at h1 with h
      · exact h
    exact ⟨⟨⟨hA, h2⟩, h4⟩, h1, h3⟩
  · rintro ⟨⟨⟨_, h2⟩, h4⟩, h1, h3⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

lemma inner_sum {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (p : ℕ) (a a' : ℤ) (ha : a ∈ A)
    (u u' : ℕ) (hu : u < p) :
    (∑ i : Fin L, ∑ r ∈ Finset.range p,
      (if pidx π a = some i ∧ u = r then (1:ℝ) else 0) *
        (if pidx π a' = some i ∧ u' = r then (1:ℝ) else 0)) =
      (if pidx π a = pidx π a' then (1:ℝ) else 0) * (if u = u' then (1:ℝ) else 0) := by
  have hsplit : ∀ (i : Fin L) (r : ℕ),
      (if pidx π a = some i ∧ u = r then (1:ℝ) else 0) *
        (if pidx π a' = some i ∧ u' = r then (1:ℝ) else 0) =
      (if pidx π a = some i ∧ pidx π a' = some i then (1:ℝ) else 0) *
        (if u = r ∧ u' = r then (1:ℝ) else 0) := by
    intro i r
    by_cases h1 : pidx π a = some i <;> by_cases h2 : pidx π a' = some i <;>
      by_cases h3 : u = r <;> by_cases h4 : u' = r <;> simp [h1, h2, h3, h4]
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
  have hr : (∑ r ∈ Finset.range p, if u = r ∧ u' = r then (1:ℝ) else 0) =
      if u = u' then 1 else 0 := by
    rw [Finset.sum_eq_single u]
    · by_cases h : u = u' <;> simp [h, eq_comm]
    · intro r _ hr
      have : u ≠ r := fun h => hr h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 hu) h
  have hi : (∑ i : Fin L, if pidx π a = some i ∧ pidx π a' = some i then (1:ℝ) else 0) =
      if pidx π a = pidx π a' then 1 else 0 := by
    rw [pidx_of_mem π ha]
    rw [Finset.sum_eq_single (π ⟨a, ha⟩)]
    · by_cases h : pidx π a' = some (π ⟨a, ha⟩)
      · simp [h]
      · have h' : ¬ some (π ⟨a, ha⟩) = pidx π a' := fun e => h e.symm
        simp [h, h']
    · intro i _ hi
      have : ¬ π ⟨a, ha⟩ = i := fun h => hi h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hr, hi]

lemma sq_eq {A : Finset ℤ} {L : ℕ} (B R : Finset ℤ) (p : ℕ) (hp : 0 < p) (π : A → Fin L) :
    (squaredLoad B R p π : ℝ) = ∑ x ∈ U A B R, ∑ y ∈ U A B R,
      (if pidx π x.1 = pidx π y.1 then (1:ℝ) else 0) *
        (if residue p (x.1 + x.2) = residue p (y.1 + y.2) then (1:ℝ) else 0) := by
  unfold squaredLoad load
  push_cast
  have hcard : ∀ (i : Fin L) (r : ℕ), ((unmarkedClass (part π i) B R p r).card : ℝ) ^ 2 =
      ∑ x ∈ U A B R, ∑ y ∈ U A B R,
        (if pidx π x.1 = some i ∧ residue p (x.1 + x.2) = r then (1:ℝ) else 0) *
          (if pidx π y.1 = some i ∧ residue p (y.1 + y.2) = r then (1:ℝ) else 0) := by
    intro i r
    rw [unmarkedClass_eq, Finset.card_filter]
    push_cast
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hcard]
  have step : ∀ (s : Finset (ℤ × ℤ)) (F : Fin L → ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ),
      (∑ i : Fin L, ∑ r ∈ Finset.range p, ∑ x ∈ s, ∑ y ∈ s, F i r x y) =
        ∑ x ∈ s, ∑ y ∈ s, ∑ i : Fin L, ∑ r ∈ Finset.range p, F i r x y := by
    intro s F
    calc (∑ i : Fin L, ∑ r ∈ Finset.range p, ∑ x ∈ s, ∑ y ∈ s, F i r x y)
        = ∑ i : Fin L, ∑ x ∈ s, ∑ r ∈ Finset.range p, ∑ y ∈ s, F i r x y :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin L, ∑ x ∈ s, ∑ y ∈ s, ∑ r ∈ Finset.range p, F i r x y :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x ∈ s, ∑ i : Fin L, ∑ y ∈ s, ∑ r ∈ Finset.range p, F i r x y := Finset.sum_comm
      _ = ∑ x ∈ s, ∑ y ∈ s, ∑ i : Fin L, ∑ r ∈ Finset.range p, F i r x y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [step]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
  have hxA : x.1 ∈ A := by
    simp only [U, Finset.mem_filter, Finset.mem_product] at hx
    exact hx.1.1
  have hu : residue p (x.1 + x.2) < p := by
    unfold residue
    have h0 : 0 ≤ (x.1 + x.2) % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have h1 : (x.1 + x.2) % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    omega
  exact inner_sum π p x.1 y.1 hxA _ _ hu

lemma sum_ite_div {α : Type*} (S : Finset α) (E : α → Prop) [DecidablePred E] :
    (∑ x ∈ S, if E x then (1:ℝ) else 0) / S.card = unifProb S E := by
  unfold unifProb
  rw [Finset.sum_boole]
  congr 3
  ext x
  simp

lemma unifProb_nonneg {α : Type*} (S : Finset α) (E : α → Prop) : 0 ≤ unifProb S E := by
  unfold unifProb; positivity

lemma unifProb_le_one {α : Type*} (S : Finset α) (E : α → Prop) : unifProb S E ≤ 1 := by
  unfold unifProb
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    classical
    exact_mod_cast Finset.card_filter_le _ _

lemma swap4 {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (F : α → β → γ → γ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ x ∈ u, ∑ y ∈ u, F a b x y) =
      ∑ x ∈ u, ∑ y ∈ u, ∑ a ∈ s, ∑ b ∈ t, F a b x y := by
  calc (∑ a ∈ s, ∑ b ∈ t, ∑ x ∈ u, ∑ y ∈ u, F a b x y)
      = ∑ a ∈ s, ∑ x ∈ u, ∑ b ∈ t, ∑ y ∈ u, F a b x y :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ s, ∑ x ∈ u, ∑ y ∈ u, ∑ b ∈ t, F a b x y :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x ∈ u, ∑ a ∈ s, ∑ y ∈ u, ∑ b ∈ t, F a b x y := Finset.sum_comm
    _ = ∑ x ∈ u, ∑ y ∈ u, ∑ a ∈ s, ∑ b ∈ t, F a b x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm

lemma avg_eq {A : Finset ℤ} {L : ℕ} (B R : Finset ℤ) (S1 : Finset ℕ) (hS1 : ∀ p ∈ S1, 0 < p)
    (S2 : Finset (A → Fin L)) :
    unifAvg (S1 ×ˢ S2) (fun x => (squaredLoad B R x.1 x.2 : ℝ)) =
      ∑ x ∈ U A B R, ∑ y ∈ U A B R,
        unifProb S1 (fun p => residue p (x.1 + x.2) = residue p (y.1 + y.2)) *
          unifProb S2 (fun π => pidx π x.1 = pidx π y.1) := by
  unfold unifAvg
  rw [Finset.sum_congr rfl (fun z hz => sq_eq B R z.1 (hS1 _ (Finset.mem_product.1 hz).1) z.2)]
  rw [Finset.sum_product, Finset.card_product, swap4, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sum_ite_div, ← sum_ite_div, div_mul_div_comm, Finset.sum_mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma res_eq_iff (p : ℕ) (hp : 0 < p) (u v : ℤ) :
    residue p u = residue p v ↔ (p : ℤ) ∣ u - v := by
  unfold residue
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg _ hp'
  have h2 : 0 ≤ v % (p : ℤ) := Int.emod_nonneg _ hp'
  constructor
  · intro h
    have h' : u % (p : ℤ) = v % (p : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) h
      simpa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] using this
    have hm : Int.ModEq p v u := h'.symm
    exact hm.dvd
  · intro h
    have hm : Int.ModEq p v u := Int.modEq_iff_dvd.mpr h
    have : u % (p : ℤ) = v % (p : ℤ) := hm.symm
    rw [this]

lemma term_le {A : Finset ℤ} {L : ℕ} (S1 : Finset ℕ) (S2 : Finset (A → Fin L)) (ε : ℝ)
    (hε : 0 ≤ ε) (x y : ℤ × ℤ)
    (hcong : x.1 + x.2 ≠ y.1 + y.2 →
      unifProb S1 (fun p => residue p (x.1 + x.2) = residue p (y.1 + y.2)) ≤ ε)
    (hsame : x.1 ≠ y.1 → unifProb S2 (fun π => pidx π x.1 = pidx π y.1) ≤ 1 / (L : ℝ)) :
    unifProb S1 (fun p => residue p (x.1 + x.2) = residue p (y.1 + y.2)) *
        unifProb S2 (fun π => pidx π x.1 = pidx π y.1) ≤
      (if x = y then (1:ℝ) else 0) + ε * (if x.1 = y.1 then (1:ℝ) else 0) +
        (if x.1 + x.2 = y.1 + y.2 then (1:ℝ) else 0) * (1 / (L : ℝ)) + ε * (1 / (L : ℝ)) := by
  set a := unifProb S1 (fun p => residue p (x.1 + x.2) = residue p (y.1 + y.2))
  set b := unifProb S2 (fun π => pidx π x.1 = pidx π y.1)
  have ha0 : 0 ≤ a := unifProb_nonneg _ _
  have hb0 : 0 ≤ b := unifProb_nonneg _ _
  have ha1 : a ≤ 1 := unifProb_le_one _ _
  have hb1 : b ≤ 1 := unifProb_le_one _ _
  have hL : 0 ≤ 1 / (L : ℝ) := by positivity
  have hεL : 0 ≤ ε * (1 / (L : ℝ)) := by positivity
  have hI1 : 0 ≤ ε * (if x.1 = y.1 then (1:ℝ) else 0) := by
    apply mul_nonneg hε; split_ifs <;> norm_num
  have hI2 : 0 ≤ (if x.1 + x.2 = y.1 + y.2 then (1:ℝ) else 0) * (1 / (L : ℝ)) := by
    apply mul_nonneg _ hL; split_ifs <;> norm_num
  have hab : a * b ≤ 1 := by nlinarith
  by_cases hxy : x = y
  · simp only [hxy, if_true] at *
    linarith
  · simp only [hxy, if_false]
    by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h => hxy (Prod.ext h1 h)
      have hs : x.1 + x.2 ≠ y.1 + y.2 := by omega
      have := hcong hs
      have : a * b ≤ ε := by nlinarith
      rw [if_pos h1, if_neg hs]
      linarith
    · have hb := hsame h1
      by_cases hs : x.1 + x.2 = y.1 + y.2
      · have : a * b ≤ 1 / (L : ℝ) := by nlinarith
        simp only [hs, if_true]
        linarith
      · have ha := hcong hs
        have : a * b ≤ ε * (1 / (L : ℝ)) := mul_le_mul ha hb hb0 (le_trans ha0 ha)
        simp only [hs, if_false]
        linarith

lemma inner_le (A B R : Finset ℤ) (x : ℤ × ℤ) (hx : x ∈ U A B R) (ε Linv τ : ℝ)
    (hτ : (countIn A B (x.1 + x.2) : ℝ) ≤ τ) (hε : 0 ≤ ε) (hL : 0 ≤ Linv) :
    (∑ y ∈ U A B R, ((if x = y then (1:ℝ) else 0) + ε * (if x.1 = y.1 then (1:ℝ) else 0) +
        (if x.1 + x.2 = y.1 + y.2 then (1:ℝ) else 0) * Linv + ε * Linv)) ≤
      1 + ε * B.card + τ * Linv + (U A B R).card * ε * Linv := by
  classical
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq, if_pos hx]
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_boole, Finset.sum_boole]
  have h1 : ((U A B R).filter (fun y => x.1 = y.1)).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, U, Finset.mem_filter,
        Finset.mem_product] at hy
      exact hy.1.1.2
    · intro y hy z hz hyz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hz
      exact Prod.ext (hy.2.symm.trans hz.2) hyz
  have h2 : ((U A B R).filter (fun y => x.1 + x.2 = y.1 + y.2)).card ≤ countIn A B (x.1 + x.2) := by
    unfold countIn
    apply Finset.card_le_card
    intro y hy
    simp only [U, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1.1, hy.2.symm⟩
  have h1' : (((U A B R).filter (fun y => x.1 = y.1)).card : ℝ) ≤ B.card := by exact_mod_cast h1
  have h2' : (((U A B R).filter (fun y => x.1 + x.2 = y.1 + y.2)).card : ℝ) ≤ τ :=
    le_trans (by exact_mod_cast h2) hτ
  have := mul_le_mul_of_nonneg_left h1' hε
  have := mul_le_mul_of_nonneg_right h2' hL
  nlinarith

lemma poly_add (H κ n : ℕ) (a b : ℤ) (ha : PolyBounded H κ n a) (hb : PolyBounded H κ n b) :
    PolyBounded (2 * H + 1) (κ + 5) n (a + b) := by
  unfold PolyBounded at *
  have h1 : ((n : ℤ) + 2) ^ κ ≤ ((n : ℤ) + 2) ^ (κ + 5) :=
    pow_le_pow_right₀ (by omega) (by omega)
  have h0 : 0 ≤ ((n : ℤ) + 2) ^ κ := by positivity
  have habs := abs_add_le a b
  push_cast
  nlinarith

lemma primeSpaceP_eq (P : ℕ) (hP : 2 ≤ P) :
    primeSpaceP P = (Finset.Icc ⌈(P : ℝ)⌉₊ ⌊2 * (P : ℝ)⌋₊).filter Nat.Prime := by
  have e1 : ⌈(P : ℝ)⌉₊ = P := Nat.ceil_natCast _
  have e2 : ⌊2 * (P : ℝ)⌋₊ = 2 * P := by
    rw [show 2 * (P : ℝ) = ((2 * P : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  rw [e1, e2]
  unfold primeSpaceP
  ext q
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.le⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
    rintro rfl
    have := h3.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 _)
    omega

theorem main (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (τ L Rp : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      HeavyCoveredP A B R τ → 1 ≤ L → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifAvg (primeSpaceP Rp ×ˢ balancedSpace A L) (fun x => (squaredLoad B R x.1 x.2 : ℝ)) ≤
        (A.card : ℝ) ^ 2 + τ * (A.card : ℝ) ^ 2 / L + C * (A.card : ℝ) ^ 3 * Real.log ((A.card : ℝ) + 2) / Rp +
          C * (A.card : ℝ) ^ 4 * Real.log ((A.card : ℝ) + 2) / (L * Rp) := by
  classical
  obtain ⟨C, hC, h22⟩ := lemma_2_2 (2 * H + 1) (κ + 5)
  refine ⟨C, hC, ?_⟩
  intro A B R τ L P hB hAb hBb hcov hL1 hP2n hP5
  set n := A.card with hndef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP2n
  have hPpos : (0 : ℝ) < P := by linarith
  have hPhi : (P : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (κ + 5) := by
    have h2 : ((n : ℝ) + 2) ^ 5 ≤ ((n : ℝ) + 2) ^ (κ + 5) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (1 : ℝ) ≤ ((2 * H + 1 : ℕ) : ℝ) := by push_cast; linarith [(H.cast_nonneg : (0:ℝ) ≤ H)]
    have h4 : 0 ≤ ((n : ℝ) + 2) ^ (κ + 5) := by positivity
    nlinarith
  set ε := C * Real.log ((n : ℝ) + 2) / P with hεdef
  have hlogpos : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hS1pos : ∀ p ∈ primeSpaceP P, 0 < p := by
    intro p hp
    unfold primeSpaceP at hp
    exact (Finset.mem_filter.1 hp).2.pos
  have hcong : ∀ x ∈ U A B R, ∀ y ∈ U A B R, x.1 + x.2 ≠ y.1 + y.2 →
      unifProb (primeSpaceP P) (fun p => residue p (x.1 + x.2) = residue p (y.1 + y.2)) ≤ ε := by
    intro x hx y hy hs
    simp only [U, Finset.mem_filter, Finset.mem_product] at hx hy
    have e : unifProb (primeSpaceP P) (fun p => residue p (x.1 + x.2) = residue p (y.1 + y.2)) =
        unifProb (primeSpaceP P) (fun p => (p : ℤ) ∣ (x.1 + x.2) - (y.1 + y.2)) := by
      unfold unifProb
      congr 3
      ext p
      simp only [Finset.mem_filter]
      exact and_congr_right (fun hp => res_eq_iff p (hS1pos p hp) _ _)
    rw [e, primeSpaceP_eq P hP2n]
    exact h22 n (P : ℝ) (x.1 + x.2) (y.1 + y.2) hs
      (poly_add H κ n _ _ (hAb _ hx.1.1) (hBb _ hx.1.2))
      (poly_add H κ n _ _ (hAb _ hy.1.1) (hBb _ hy.1.2)) hP2 hPhi
  have hsame : ∀ x ∈ U A B R, ∀ y ∈ U A B R, x.1 ≠ y.1 →
      unifProb (balancedSpace A L) (fun π => pidx π x.1 = pidx π y.1) ≤ 1 / (L : ℝ) := by
    intro x hx y hy hne
    simp only [U, Finset.mem_filter, Finset.mem_product] at hx hy
    have e : unifProb (balancedSpace A L) (fun π => pidx π x.1 = pidx π y.1) =
        unifProb (balancedSpace A L) (fun π => π ⟨x.1, hx.1.1⟩ = π ⟨y.1, hy.1.1⟩) := by
      unfold unifProb
      congr 3
      ext π
      simp only [Finset.mem_filter]
      rw [pidx_of_mem π hx.1.1, pidx_of_mem π hy.1.1, Option.some_inj]
    rw [e]
    exact balanced_pair_prob A L _ _ (fun h => hne (congrArg Subtype.val h))
  have hτ : ∀ x ∈ U A B R, (countIn A B (x.1 + x.2) : ℝ) ≤ τ := by
    intro x hx
    simp only [U, Finset.mem_filter, Finset.mem_product] at hx
    by_contra hlt
    push Not at hlt
    have hlt' : τ < countIn A B (x.1 + x.2) := by exact_mod_cast hlt
    apply hx.2
    apply hcov
    refine ⟨?_, le_of_lt hlt'⟩
    unfold countIn
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx.1.1, hx.1.2⟩, rfl⟩⟩
  rw [avg_eq B R (primeSpaceP P) hS1pos (balancedSpace A L)]
  have hUnn : (U A B R).card ≤ n * n := by
    calc (U A B R).card ≤ (A ×ˢ B).card := Finset.card_filter_le _ _
      _ = n * n := by rw [Finset.card_product, hB]
  have hUcard : ((U A B R).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : ((U A B R).card : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast hUnn
    linarith [sq (n : ℝ)]
  have hBc : (B.card : ℝ) = n := by exact_mod_cast hB
  have hLinv : 0 ≤ 1 / (L : ℝ) := by positivity
  set Q := 1 + ε * n + τ * (1 / (L : ℝ)) + (n : ℝ) ^ 2 * ε * (1 / (L : ℝ)) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hfin : ∀ x ∈ U A B R,
      1 + ε * B.card + τ * (1 / (L : ℝ)) + (U A B R).card * ε * (1 / (L : ℝ)) ≤ Q := by
    intro x _
    have h1 : ((U A B R).card : ℝ) * ε * (1 / (L : ℝ)) ≤ (n : ℝ) ^ 2 * ε * (1 / (L : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hUcard (mul_nonneg hε0 hLinv)
      linarith [mul_assoc ((U A B R).card : ℝ) ε (1 / (L : ℝ)),
        mul_assoc ((n : ℝ) ^ 2) ε (1 / (L : ℝ))]
    rw [hBc, hQ]
    linarith
  calc ∑ x ∈ U A B R, ∑ y ∈ U A B R,
        unifProb (primeSpaceP P) (fun p => residue p (x.1 + x.2) = residue p (y.1 + y.2)) *
          unifProb (balancedSpace A L) (fun π => pidx π x.1 = pidx π y.1)
      ≤ ∑ x ∈ U A B R, ∑ y ∈ U A B R,
        ((if x = y then (1:ℝ) else 0) + ε * (if x.1 = y.1 then (1:ℝ) else 0) +
          (if x.1 + x.2 = y.1 + y.2 then (1:ℝ) else 0) * (1 / (L : ℝ)) + ε * (1 / (L : ℝ))) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        exact term_le _ _ ε hε0 x y (hcong x hx y hy) (hsame x hx y hy)
    _ ≤ ∑ x ∈ U A B R, Q := by
        apply Finset.sum_le_sum
        intro x hx
        exact (inner_le A B R x hx ε (1 / (L : ℝ)) τ (hτ x hx) hε0 hLinv).trans (hfin x hx)
    _ = ((U A B R).card : ℝ) * Q := by simp
    _ ≤ (n : ℝ) ^ 2 * Q := mul_le_mul_of_nonneg_right hUcard hQ0
    _ = (n : ℝ) ^ 2 + τ * (n : ℝ) ^ 2 / L + C * (n : ℝ) ^ 3 * Real.log ((n : ℝ) + 2) / P +
          C * (n : ℝ) ^ 4 * Real.log ((n : ℝ) + 2) / (L * P) := by
        rw [hQ, hεdef]
        field_simp
        ring

end RS3_PA_lemma_4_3

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param in
theorem solution (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (τ L Rp : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      HeavyCoveredP A B R τ → 1 ≤ L → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifAvg (primeSpaceP Rp ×ˢ balancedSpace A L) (fun x => (squaredLoad B R x.1 x.2 : ℝ)) ≤
        (A.card : ℝ) ^ 2 + τ * (A.card : ℝ) ^ 2 / L + C * (A.card : ℝ) ^ 3 * Real.log ((A.card : ℝ) + 2) / Rp +
          C * (A.card : ℝ) ^ 4 * Real.log ((A.card : ℝ) + 2) / (L * Rp) :=
  RS3_PA_lemma_4_3.main H κ
