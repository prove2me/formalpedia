-- Prove2me | solution 1 for OracleDistill.corollary_12_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:41:20.917536+00:00
-- url     : https://prove2.me/submissions/a37e5476-ed80-46d7-8aab-e2e84bd1e20d

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Theorems.hex_03.hex_1e.Thm_OracleDistill_lemma_12

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace C122

open Real

lemma exp_neg_le (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg ht
  have hpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
  have h2 : Real.exp (-t) ≤ 1 / (1 + t + t ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  refine h2.trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (t ^ 2)]

lemma log_ge (δ : ℝ) (hδ : 0 ≤ δ) : 2 * δ / (2 + δ) ≤ Real.log (1 + δ) := by
  rcases eq_or_lt_of_le hδ with h | h
  · subst h; simp
  · have hs := Real.hasSum_log_one_add_inv (inv_pos.mpr h)
    rw [inv_inv] at hs
    have hle := le_hasSum hs 0 (fun k _ => by positivity)
    have e : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * δ⁻¹ + 1)) ^ (2 * 0 + 1) =
        2 * δ / (2 + δ) := by
      have h2 : (2 + δ) ≠ 0 := by positivity
      have h3 : δ ≠ 0 := h.ne'
      have key : (1 : ℝ) / (2 * δ⁻¹ + 1) = δ / (2 + δ) := by
        have h4 : (2 * δ⁻¹ + 1) = (2 + δ) / δ := by field_simp
        rw [h4, one_div_div]
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one, key]
      ring
    rw [e] at hle
    exact hle

/-- `Pr[H = h]` as a product over the blocks. -/
lemma hitProb_prod {L : ℕ} (η : ℝ) (h : Fin L → Bool) :
    hitProb η h = ∏ l, (if h l = true then η else 1 - η) := by
  unfold hitProb weight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  rw [Finset.filter_not, Finset.card_univ_sdiff, Fintype.card_fin]

lemma hitProb_nonneg {L : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (h : Fin L → Bool) :
    0 ≤ hitProb η h := by
  unfold hitProb
  apply mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- The moment generating function of a count of hits on a set of blocks. -/
lemma mgf {L : ℕ} (η t : ℝ) (P : Fin L → Prop) [DecidablePred P] :
    ∑ h : Fin L → Bool, hitProb η h *
      Real.exp (t * ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)) =
      (1 - η + η * Real.exp t) ^ (Finset.univ.filter fun l => P l).card := by
  have e1 : ∀ h : Fin L → Bool, hitProb η h *
      Real.exp (t * ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)) =
      ∏ l, ((if h l = true then η else 1 - η) * (if h l = true ∧ P l then Real.exp t else 1)) := by
    intro h
    rw [hitProb_prod, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul]
    ring_nf
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun l (b : Bool) => (if b = true then η else 1 - η) *
      (if b = true ∧ P l then Real.exp t else 1))]
  have e2 : ∀ l, ∑ b : Bool, ((if b = true then η else 1 - η) *
      (if b = true ∧ P l then Real.exp t else 1)) = if P l then 1 - η + η * Real.exp t else 1 := by
    intro l
    rw [Fintype.sum_bool]
    by_cases hP : P l <;> simp [hP] <;> ring
  simp_rw [e2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma upper_tail {L : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (P : Fin L → Prop) [DecidablePred P]
    (a t : ℝ) (ht : 0 ≤ t) :
    ∑ h : Fin L → Bool, (if a ≤ ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)
      then hitProb η h else 0) ≤
      Real.exp (-t * a) * (1 - η + η * Real.exp t) ^ (Finset.univ.filter fun l => P l).card := by
  rw [← mgf η t P, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have hP := hitProb_nonneg h0 h1 h
  split_ifs with hc
  · have : 1 ≤ Real.exp (-t * a) * Real.exp (t * ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    nlinarith
  · positivity

lemma lower_tail {L : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (P : Fin L → Prop) [DecidablePred P]
    (a t : ℝ) (ht : 0 ≤ t) :
    ∑ h : Fin L → Bool, (if ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ) < a
      then hitProb η h else 0) ≤
      Real.exp (t * a) * (1 - η + η * Real.exp (-t)) ^ (Finset.univ.filter fun l => P l).card := by
  rw [← mgf η (-t) P, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  have hP := hitProb_nonneg h0 h1 h
  split_ifs with hc
  · have : 1 ≤ Real.exp (t * a) * Real.exp (-t * ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    nlinarith
  · positivity

lemma pow_le_exp (x : ℝ) (hx : -1 ≤ x) (s : ℕ) : (1 + x) ^ s ≤ Real.exp (s * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) s

lemma hit_total {L : ℕ} (η : ℝ) : ∑ h : Fin L → Bool, hitProb η h = 1 := by
  have := mgf (L := L) η 0 (fun _ => False)
  simp only [zero_mul, Real.exp_zero, mul_one, Real.exp_zero] at this
  rw [this]
  simp

/-- Lower tail: a count on `s > (2+u)L/4` blocks falls below `ηL/2` with small probability. -/
lemma bit_true {L : ℕ} {η u : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (P : Fin L → Prop) [DecidablePred P]
    (hs : (2 + u) * L / 4 < ((Finset.univ.filter fun l => P l).card : ℝ)) :
    ∑ h : Fin L → Bool, (if ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ) < η * L / 2
      then hitProb η h else 0) ≤ Real.exp (-(u ^ 2 * η * L / (8 * (2 + u)))) := by
  set s : ℝ := ((Finset.univ.filter fun l => P l).card : ℝ) with hsdef
  have hsL : s ≤ L := by
    rw [hsdef]
    have := Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun l => P l)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hspos : 0 < s := by nlinarith
  rcases eq_or_lt_of_le h0 with hη | hη
  · subst hη
    have : ∀ h : Fin L → Bool, ¬ (((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ) <
        0 * L / 2) := by intro h; simp
    simp only [this, if_false, Finset.sum_const_zero]
    exact (Real.exp_pos _).le
  · set t := 1 - L / (2 * s) with htdef
    have ht0 : 0 ≤ t := by
      rw [htdef, sub_nonneg, div_le_one (by positivity)]; nlinarith
    have hlt := lower_tail h0 h1 P (η * L / 2) t ht0
    refine hlt.trans ?_
    have hx : -1 ≤ η * (Real.exp (-t) - 1) := by
      have : 0 < Real.exp (-t) := Real.exp_pos _
      nlinarith
    have hpow := pow_le_exp (η * (Real.exp (-t) - 1)) hx (Finset.univ.filter fun l => P l).card
    have e1 : (1 - η + η * Real.exp (-t)) = 1 + η * (Real.exp (-t) - 1) := by ring
    rw [e1]
    calc Real.exp (t * (η * L / 2)) * (1 + η * (Real.exp (-t) - 1)) ^ (Finset.univ.filter fun l => P l).card
        ≤ Real.exp (t * (η * L / 2)) * Real.exp (s * (η * (Real.exp (-t) - 1))) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (t * (η * L / 2) + s * (η * (Real.exp (-t) - 1))) := by rw [Real.exp_add]
      _ ≤ Real.exp (-(u ^ 2 * η * L / (8 * (2 + u)))) := by
          apply Real.exp_le_exp.mpr
          have hq := exp_neg_le t ht0
          have hst : s * t = s - L / 2 := by rw [htdef]; field_simp
          have h2 : t * (η * L / 2) + s * (η * (Real.exp (-t) - 1)) ≤
              t * (η * L / 2) + s * (η * (-t + t ^ 2 / 2)) := by
            have : s * η * (Real.exp (-t) - 1) ≤ s * η * (-t + t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            nlinarith
          have h3 : t * (η * L / 2) + s * (η * (-t + t ^ 2 / 2)) =
              -(η * (s - L / 2) ^ 2 / (2 * s)) := by
            rw [htdef]; field_simp; ring
          have h4 : u ^ 2 * η * L / (8 * (2 + u)) ≤ η * (s - L / 2) ^ 2 / (2 * s) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hd : 0 ≤ s - (2 + u) * L / 4 := by linarith
            have key : u ^ 2 * L * (2 * s) ≤ (s - L / 2) ^ 2 * (8 * (2 + u)) := by
              nlinarith [mul_nonneg (mul_nonneg hu0.le hL0) hd, mul_nonneg hd hd]
            nlinarith [mul_le_mul_of_nonneg_left key hη.le]
          linarith

/-- Upper tail: a count on `s ≤ (2-u)L/4` blocks reaches `ηL/2` with small probability. -/
lemma bit_false {L : ℕ} {η u : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (P : Fin L → Prop) [DecidablePred P]
    (hs : ((Finset.univ.filter fun l => P l).card : ℝ) ≤ (2 - u) * L / 4) :
    ∑ h : Fin L → Bool, (if η * L / 2 ≤ ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)
      then hitProb η h else 0) ≤ Real.exp (-(u ^ 2 * η * L / (8 * (2 + u)))) := by
  set s : ℝ := ((Finset.univ.filter fun l => P l).card : ℝ) with hsdef
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rcases eq_or_lt_of_le h0 with hη | hη
  · subst hη
    have : ∑ h : Fin L → Bool, (if 0 * L / 2 ≤ ((Finset.univ.filter fun l => h l = true ∧ P l).card : ℝ)
        then hitProb 0 h else 0) ≤ ∑ h : Fin L → Bool, hitProb 0 h := by
      apply Finset.sum_le_sum; intro h _
      split_ifs
      · exact le_rfl
      · exact hitProb_nonneg le_rfl (by norm_num) h
    rw [hit_total] at this
    simpa using this
  · set δ := u / (2 - u) with hδ
    have h2u : 0 < 2 - u := by linarith
    have hδ0 : 0 < δ := div_pos hu0 h2u
    set t := Real.log (1 + δ) with htdef
    have ht0 : 0 ≤ t := Real.log_nonneg (by linarith)
    have het : Real.exp t = 1 + δ := Real.exp_log (by linarith)
    have hut := upper_tail h0 h1 P (η * L / 2) t ht0
    refine hut.trans ?_
    rw [het]
    have hx : -1 ≤ η * δ := by nlinarith
    have hpow := pow_le_exp (η * δ) hx (Finset.univ.filter fun l => P l).card
    have e1 : (1 - η + η * (1 + δ)) = 1 + η * δ := by ring
    rw [e1]
    set s0 := (2 - u) * L / 4 with hs0
    have ha : η * L / 2 = (1 + δ) * (s0 * η) := by
      rw [hδ, hs0]; field_simp; ring
    calc Real.exp (-t * (η * L / 2)) * (1 + η * δ) ^ (Finset.univ.filter fun l => P l).card
        ≤ Real.exp (-t * (η * L / 2)) * Real.exp (s * (η * δ)) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-t * (η * L / 2) + s * (η * δ)) := by rw [Real.exp_add]
      _ ≤ Real.exp (-(u ^ 2 * η * L / (8 * (2 + u)))) := by
          apply Real.exp_le_exp.mpr
          have hlog := log_ge δ hδ0.le
          have h1' : s * (η * δ) ≤ s0 * (η * δ) :=
            mul_le_mul_of_nonneg_right hs (by positivity)
          have h2' : -t * (η * L / 2) + s0 * (η * δ) ≤ -(s0 * η) * (δ ^ 2 / (2 + δ)) := by
            rw [ha]
            have : (1 + δ) * (2 * δ / (2 + δ)) - δ = δ ^ 2 / (2 + δ) := by
              field_simp; ring
            have hs0η : 0 ≤ s0 * η := by rw [hs0]; positivity
            have : (1 + δ) * (2 * δ / (2 + δ)) ≤ (1 + δ) * t :=
              mul_le_mul_of_nonneg_left hlog (by linarith)
            nlinarith
          have h3' : s0 * η * (δ ^ 2 / (2 + δ)) = η * L * u ^ 2 / (4 * (4 - u)) := by
            have h4u : (4 - u) ≠ 0 := by linarith
            have h2u' : (2 - u) ≠ 0 := h2u.ne'
            have h2d : (2 + u / (2 - u)) = (4 - u) / (2 - u) := by field_simp; ring
            rw [hs0, hδ, h2d]; field_simp
          have h4' : u ^ 2 * η * L / (8 * (2 + u)) ≤ η * L * u ^ 2 / (4 * (4 - u)) := by
            rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
            have : 0 ≤ u ^ 2 * η * L := by positivity
            nlinarith
          nlinarith

end C122

/-- **Corollary 12.2** (Aggregation error under low-weight response errors; arXiv:2609.31596v1,
Corollary 12.2, p. 49). Set the threshold to `w* = ηL/2`. If `p_t < 1/2` and the response error
pattern is typical, `τ ∈ T`, then for all `x, y, f`,
`ϵ_agg(x, y; f, τ) ≤ 2√m exp(−(1 − 2p_t)² ηL / (16(3 − 2p_t)))` (C8).
The seed is a unit vector, `η = |⟨0^n|Θ_s⟩|²`, `p_t ∈ [0, 1/2)`, `m ≥ 1`. -/
theorem solution {n m L : ℕ} (hm : 1 ≤ m) (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (pt : ℝ)
    (hpt0 : 0 ≤ pt) (hpt : pt < 1 / 2) (τ : Fin L → Bits m) (hτ : IsTypical pt τ)
    (f : Bits n → Bits m) (x : Bits n) (y : Bits m) :
    epsAgg Θs L (matchedPower Θs * L / 2) f x y τ ≤
      2 * Real.sqrt m *
        Real.exp (-((1 - 2 * pt) ^ 2 * matchedPower Θs * L / (16 * (3 - 2 * pt)))) := by
  set η := matchedPower Θs with hηdef
  have hη0 : 0 ≤ η := by rw [hηdef]; unfold matchedPower; positivity
  have hη1 : η ≤ 1 := by
    rw [hηdef]; unfold matchedPower
    unfold IsUnitVec at hΘ
    rw [← hΘ]
    exact Finset.single_le_sum (f := fun z => ‖Θs z‖ ^ 2) (fun z _ => by positivity)
      (Finset.mem_univ _)
  set u := 1 - 2 * pt with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu1 : u ≤ 1 := by rw [hu]; linarith
  have h2u : 3 - 2 * pt = 2 + u := by rw [hu]; ring
  set Bd := Real.exp (-(u ^ 2 * η * L / (8 * (2 + u)))) with hBd
  have h12 := lemma_12 Θs hΘ (η * L / 2) f x y τ
  -- the per-bit bounds
  have hbit : ∀ j : Fin m, ∑ h : Fin L → Bool,
      (if respVec (η * L / 2) f x τ h j ≠ f x j then hitProb η h else 0) ≤ Bd := by
    intro j
    have hcw := hτ j
    unfold respVec branchCount
    cases hfj : f x j
    · -- `f(x)_j = 0`: the count is on the error blocks
      have e1 : ∀ h : Fin L → Bool,
          (if decide (η * L / 2 ≤ ((Finset.univ.filter fun l => h l = true ∧
              xor (τ l j) false = true).card : ℝ)) ≠ false then hitProb η h else 0) =
          (if η * L / 2 ≤ ((Finset.univ.filter fun l => h l = true ∧
              xor (τ l j) false = true).card : ℝ) then hitProb η h else 0) := by
        intro h; congr 1; simp
      simp_rw [e1]
      apply C122.bit_false hη0 hη1 hu0 hu1 (fun l => xor (τ l j) false = true)
      have : (Finset.univ.filter fun l => xor (τ l j) false = true) =
          Finset.univ.filter fun l => τ l j = true := by
        ext l; simp
      rw [this]
      unfold colWeight at hcw
      have e2 : (1 / 4 + pt / 2) * (L : ℝ) = (2 - u) * L / 4 := by rw [hu]; ring
      linarith
    · -- `f(x)_j = 1`: the count is on the error-free blocks
      have e1 : ∀ h : Fin L → Bool,
          (if decide (η * L / 2 ≤ ((Finset.univ.filter fun l => h l = true ∧
              xor (τ l j) true = true).card : ℝ)) ≠ true then hitProb η h else 0) =
          (if ((Finset.univ.filter fun l => h l = true ∧
              xor (τ l j) true = true).card : ℝ) < η * L / 2 then hitProb η h else 0) := by
        intro h; congr 1; simp
      simp_rw [e1]
      apply C122.bit_true hη0 hη1 hu0 hu1 (fun l => xor (τ l j) true = true)
      have : (Finset.univ.filter fun l => xor (τ l j) true = true) =
          Finset.univ.filter fun l => ¬ (τ l j = true) := by
        ext l; simp
      rw [this, Finset.filter_not, Finset.card_univ_sdiff, Fintype.card_fin]
      unfold colWeight at hcw
      have hle : (Finset.univ.filter fun l => τ l j = true).card ≤ L := by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun l => τ l j = true)
        rwa [Finset.card_univ, Fintype.card_fin] at this
      rw [Nat.cast_sub hle]
      have e2 : (1 / 4 + pt / 2) * (L : ℝ) = (2 - u) * L / 4 := by rw [hu]; ring
      linarith
  -- union bound over the response bits
  have hmis : mismatchProb η (η * L / 2) f x τ ≤ m * Bd := by
    unfold mismatchProb
    calc ∑ h : Fin L → Bool, (if respVec (η * L / 2) f x τ h ≠ f x then hitProb η h else 0)
        ≤ ∑ h : Fin L → Bool, ∑ j : Fin m,
            (if respVec (η * L / 2) f x τ h j ≠ f x j then hitProb η h else 0) := by
          apply Finset.sum_le_sum
          intro h _
          split_ifs with hne
          · obtain ⟨j, hj⟩ : ∃ j, respVec (η * L / 2) f x τ h j ≠ f x j := by
              by_contra hc; push_neg at hc; exact hne (funext hc)
            calc hitProb η h = (if respVec (η * L / 2) f x τ h j ≠ f x j then hitProb η h else 0) := by
                  rw [if_pos hj]
              _ ≤ _ := Finset.single_le_sum (f := fun j => (if respVec (η * L / 2) f x τ h j ≠ f x j
                  then hitProb η h else 0)) (fun j _ => by
                    split_ifs
                    · exact C122.hitProb_nonneg hη0 hη1 h
                    · exact le_rfl) (Finset.mem_univ j)
          · apply Finset.sum_nonneg
            intro j _
            split_ifs
            · exact C122.hitProb_nonneg hη0 hη1 h
            · exact le_rfl
      _ = ∑ j : Fin m, ∑ h : Fin L → Bool,
            (if respVec (η * L / 2) f x τ h j ≠ f x j then hitProb η h else 0) := Finset.sum_comm
      _ ≤ ∑ j : Fin m, Bd := Finset.sum_le_sum fun j _ => hbit j
      _ = m * Bd := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- conclusion
  have hBd : Real.sqrt Bd = Real.exp (-(u ^ 2 * η * L / (16 * (2 + u)))) := by
    rw [hBd]
    have : Real.exp (-(u ^ 2 * η * L / (8 * (2 + u)))) =
        Real.exp (-(u ^ 2 * η * L / (16 * (2 + u)))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  calc epsAgg Θs L (η * L / 2) f x y τ ≤ 2 * Real.sqrt (mismatchProb η (η * L / 2) f x τ) := h12
    _ ≤ 2 * Real.sqrt (m * Bd) := by
        apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmis) (by norm_num)
    _ = 2 * Real.sqrt m * Real.exp (-((1 - 2 * pt) ^ 2 * η * L / (16 * (3 - 2 * pt)))) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), hBd, h2u, ← hu]
        ring

