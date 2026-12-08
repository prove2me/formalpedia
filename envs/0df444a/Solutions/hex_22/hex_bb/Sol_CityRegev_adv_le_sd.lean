-- Prove2me | solution 1 for CityRegev.adv_le_sd
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:46.75984+00:00
-- url     : https://prove2.me/submissions/9c3bf357-fc58-44b6-8f7b-ca9cd3e096a4

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegevSol

open CityRegev Matrix

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  rw [Finset.sum_boole]
  congr!

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun ω => by simp [h ω])

lemma prob_congr {Ω : Type*} [Fintype Ω] (F E : Ω → Prop) (h : ∀ ω, F ω ↔ E ω) :
    prob F = prob E := by
  have : F = E := funext fun ω => propext (h ω)
  rw [this]

lemma prob_guess {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Bool → Ω → Bool) :
    prob (fun w : Bool × Ω => (f w.1 w.2 == w.1) = true) =
      1 / 2 + (prob (fun ω => f true ω = true) - prob (fun ω => f false ω = true)) / 2 := by
  classical
  simp only [prob_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod,
    Fintype.card_bool]
  have h : ∀ ω, (if (f false ω == false) = true then (1 : ℝ) else 0)
      = 1 - (if f false ω = true then 1 else 0) := by
    intro ω; cases f false ω <;> simp
  have h' : ∀ ω, (if (f true ω == true) = true then (1 : ℝ) else 0)
      = (if f true ω = true then 1 else 0) := by
    intro ω; cases f true ω <;> simp
  simp only [h, h', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  ring

/-- guessing lemma with a reindexing of the coin space. -/
lemma prob_guess' {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω'] (e : Ω ≃ Bool × Ω')
    (F : Ω → Prop) (f : Bool → Ω' → Bool)
    (h : ∀ ω, F ω ↔ (f (e ω).1 (e ω).2 == (e ω).1) = true) :
    prob F = 1 / 2 + (prob (fun ω => f true ω = true) - prob (fun ω => f false ω = true)) / 2 := by
  rw [← prob_guess f]
  exact prob_equiv e F _ h

lemma sum_fiber {Ω Z : Type*} [Fintype Ω] [Fintype Z] [DecidableEq Z] (X : Ω → Z) (g : Z → ℝ) :
    ∑ ω, g (X ω) = ∑ z, g z * (∑ ω, if X ω = z then (1 : ℝ) else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp

lemma sum_prob_eq_one {Ω Z : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Z] (X : Ω → Z) :
    ∑ z, prob (fun ω => X ω = z) = 1 := by
  classical
  simp_rw [prob_eq_sum]
  rw [← Finset.sum_div]
  have h := sum_fiber X (fun _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [← h]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self hN

lemma prob_test {Γ Ω Z : Type*} [Fintype Γ] [Fintype Ω] [Fintype Z] (X : Ω → Z)
    (D : Γ → Z → Bool) :
    prob (fun w : Γ × Ω => D w.1 (X w.2) = true)
      = (∑ γ, ∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => X ω = z))
          / (Fintype.card Γ : ℝ) := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm, ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  dsimp only
  rw [sum_fiber X (fun z => if D γ z = true then (1 : ℝ) else 0), Finset.sum_div]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [prob_eq_sum, mul_div_assoc]

lemma half_bound {Z : Type*} [Fintype Z] (g d : Z → ℝ) (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1)
    (hd : ∑ z, d z = 0) : |∑ z, g z * d z| ≤ (1 / 2) * ∑ z, |d z| := by
  have h1 : |∑ z, g z * d z| ≤ ∑ z, g z * |d z| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (hg0 z)]
  have h2 : |∑ z, (1 - g z) * d z| ≤ ∑ z, (1 - g z) * |d z| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (by linarith [hg1 z])]
  have h3 : ∑ z, (1 - g z) * d z = -∑ z, g z * d z := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, hd]; ring
  rw [h3, abs_neg] at h2
  have h4 : ∑ z, g z * |d z| + ∑ z, (1 - g z) * |d z| = ∑ z, |d z| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  linarith

lemma sd_nonneg {Ω₁ Ω₂ Z : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Z]
    (X : Ω₁ → Z) (Y : Ω₂ → Z) : 0 ≤ sd X Y := by
  unfold sd
  have : 0 ≤ ∑ z, |prob (fun ω => X ω = z) - prob (fun ω => Y ω = z)| :=
    Finset.sum_nonneg (fun z _ => abs_nonneg _)
  linarith

theorem adv_le_sd' {Ω₁ Ω₂ Γ Z : Type*} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    [Fintype Γ] [Fintype Z] (X : Ω₁ → Z) (Y : Ω₂ → Z) (D : Γ → Z → Bool) :
    |prob (fun w : Γ × Ω₁ => D w.1 (X w.2) = true) -
        prob (fun w : Γ × Ω₂ => D w.1 (Y w.2) = true)| ≤ sd X Y := by
  classical
  rw [prob_test X D, prob_test Y D, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  have hγ : ∀ γ, |∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => X ω = z)
      - ∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => Y ω = z)| ≤ sd X Y := by
    intro γ
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    unfold sd
    refine half_bound _ _ (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num) ?_
    rw [Finset.sum_sub_distrib, sum_prob_eq_one, sum_prob_eq_one, sub_self]
  by_cases hG : (Fintype.card Γ : ℝ) = 0
  · rw [hG, div_zero]; exact sd_nonneg X Y
  · have hpos : (0 : ℝ) < Fintype.card Γ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hG)
    rw [div_le_iff₀ hpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _γ : Γ, sd X Y := Finset.sum_le_sum (fun γ _ => hγ γ)
      _ = sd X Y * Fintype.card Γ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end CityRegevSol

open CityRegev Matrix in
theorem solution {Ω₁ Ω₂ Γ Z : Type} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    [Fintype Γ] [Fintype Z] (X : Ω₁ → Z) (Y : Ω₂ → Z) (D : Γ → Z → Bool) :
    |prob (fun w : Γ × Ω₁ => D w.1 (X w.2) = true) -
        prob (fun w : Γ × Ω₂ => D w.1 (Y w.2) = true)| ≤ sd X Y :=
  CityRegevSol.adv_le_sd' X Y D
