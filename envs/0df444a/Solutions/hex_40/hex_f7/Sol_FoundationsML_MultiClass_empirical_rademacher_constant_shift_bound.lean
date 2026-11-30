-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_rademacher_constant_shift_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:24:40.173683+00:00
-- url     : https://prove2.me/submissions/f3c8d578-5b5a-40ca-a115-f10ed4508430

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open FoundationsML.MultiClass

namespace KPSAux

lemma sg_sq {m : ℕ} (σ : Fin m → Bool) (i : Fin m) :
    (if σ i then (1 : ℝ) else -1) * (if σ i then (1 : ℝ) else -1) = 1 := by
  split_ifs <;> norm_num

lemma sum_sg_mul {m : ℕ} (i j : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)
      = if i = j then (2 : ℝ) ^ m else 0 := by
  split_ifs with h
  · subst h
    simp only [sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · set f : (Fin m → Bool) → (Fin m → Bool) := fun σ => Function.update σ i (!(σ i)) with hfdef
    have hf : Function.Involutive f := by
      intro σ; funext k
      by_cases hk : k = i
      · subst hk; simp [hfdef]
      · simp [hfdef, Function.update_of_ne hk]
    have key : ∑ σ : Fin m → Bool,
        (if f σ i then (1 : ℝ) else -1) * (if f σ j then (1 : ℝ) else -1)
        = ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1) :=
      Fintype.sum_bijective f hf.bijective _ _ (fun _ => rfl)
    have hneg : ∀ σ : Fin m → Bool,
        (if f σ i then (1 : ℝ) else -1) * (if f σ j then (1 : ℝ) else -1)
          = -((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) := by
      intro σ
      have h1 : f σ i = !(σ i) := by simp [hfdef]
      have h2 : f σ j = σ j := by simp [hfdef, Function.update_of_ne (Ne.symm h)]
      rw [h1, h2]
      cases σ i <;> cases σ j <;> norm_num
    rw [Finset.sum_congr rfl (fun σ _ => hneg σ), Finset.sum_neg_distrib] at key
    linarith

lemma sum_T_sq (m : ℕ) :
    ∑ σ : Fin m → Bool, (∑ i : Fin m, (if σ i then (1 : ℝ) else -1)) ^ 2 = (2 : ℝ) ^ m * m := by
  have : ∀ σ : Fin m → Bool, (∑ i : Fin m, (if σ i then (1 : ℝ) else -1)) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1) := by
    intro σ; rw [sq, Finset.sum_mul_sum]
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin m → Bool), sum_sg_mul]
  simp [Finset.sum_ite_eq, mul_comm]

lemma sum_abs_T (m : ℕ) :
    ∑ σ : Fin m → Bool, |∑ i : Fin m, (if σ i then (1 : ℝ) else -1)| ≤
      (2 : ℝ) ^ m * Real.sqrt m := by
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
    simp [Finset.card_univ, Fintype.card_fun]
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m → Bool)))
    (f := fun σ => |∑ i : Fin m, (if σ i then (1 : ℝ) else -1)|)
  simp only [sq_abs] at hCS
  rw [hcard, sum_T_sq] at hCS
  have hb : (∑ σ : Fin m → Bool, |∑ i : Fin m, (if σ i then (1 : ℝ) else -1)|) ^ 2 ≤
      ((2 : ℝ) ^ m) ^ 2 * m := by nlinarith [hCS]
  have := Real.abs_le_sqrt hb
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
  exact (le_abs_self _).trans this

end KPSAux

open KPSAux

theorem solution {Z : Type*} (m : ℕ) (hm : 0 < m) (S : Fin m → Z) (G : Set (Z → ℝ))
    (hG : G.Nonempty) (B : ℝ) (hB : ∀ g ∈ G, ∀ z, |g z| ≤ B) (M : ℝ) (hM : 0 ≤ M) :
    EmpiricalRademacherComplexity
        {h : Z → ℝ | ∃ g ∈ G, ∃ y ∈ Set.Icc (-M) M, h = fun z => g z - y} S ≤
      EmpiricalRademacherComplexity G S + M / Real.sqrt m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set sg : (Fin m → Bool) → Fin m → ℝ := fun σ i => if σ i then (1 : ℝ) else -1 with hsg
  set a : (Fin m → Bool) → (Z → ℝ) → ℝ :=
    fun σ g => (1 / (m : ℝ)) * ∑ i : Fin m, sg σ i * g (S i) with ha
  set T : (Fin m → Bool) → ℝ := fun σ => ∑ i : Fin m, sg σ i with hT
  have hsgabs : ∀ σ i, |sg σ i| = 1 := fun σ i => by
    simp only [hsg]; split_ifs <;> norm_num
  have hbdd : ∀ σ, BddAbove ((a σ) '' G) := by
    intro σ
    refine ⟨B, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have : |∑ i : Fin m, sg σ i * g (S i)| ≤ m * B := by
      calc |∑ i : Fin m, sg σ i * g (S i)| ≤ ∑ i : Fin m, |sg σ i * g (S i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, hsgabs, one_mul]; exact hB g hg _
        _ = m * B := by simp
    simp only [ha]
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hmpos]
    linarith [le_abs_self (∑ i : Fin m, sg σ i * g (S i))]
  have hper : ∀ σ : Fin m → Bool,
      sSup ((fun h : Z → ℝ => (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * h (S i)) ''
        {h : Z → ℝ | ∃ g ∈ G, ∃ y ∈ Set.Icc (-M) M, h = fun z => g z - y})
        ≤ sSup ((a σ) '' G) + M / m * |T σ| := by
    intro σ
    obtain ⟨g₀, hg₀⟩ := hG
    apply csSup_le
    · exact ⟨_, ⟨fun z => g₀ z - 0, ⟨g₀, hg₀, 0, ⟨by linarith, hM⟩, rfl⟩, rfl⟩⟩
    · rintro _ ⟨h, ⟨g, hg, y, hy, rfl⟩, rfl⟩
      have e : (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * (g (S i) - y)
          = a σ g - y / m * T σ := by
        simp only [ha, hT, hsg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      simp only
      rw [e]
      have h1 : a σ g ≤ sSup ((a σ) '' G) := le_csSup (hbdd σ) ⟨g, hg, rfl⟩
      have h2 : -(y / m * T σ) ≤ M / m * |T σ| := by
        have hy' : |y| ≤ M := abs_le.2 ⟨hy.1, hy.2⟩
        calc -(y / m * T σ) ≤ |y / m * T σ| := neg_le_abs _
          _ = |y| / m * |T σ| := by rw [abs_mul, abs_div, Nat.abs_cast]
          _ ≤ M / m * |T σ| := by gcongr
      linarith
  unfold EmpiricalRademacherComplexity
  have hsum := sum_abs_T m
  calc (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        sSup ((fun h : Z → ℝ => (1 / (m : ℝ)) *
          ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * h (S i)) ''
          {h : Z → ℝ | ∃ g ∈ G, ∃ y ∈ Set.Icc (-M) M, h = fun z => g z - y})
      ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, (sSup ((a σ) '' G) + M / m * |T σ|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hper σ) (by positivity)
    _ = (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, sSup ((a σ) '' G) +
          (1 / (2 : ℝ) ^ m) * (M / m) * ∑ σ : Fin m → Bool, |T σ| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, sSup ((a σ) '' G) +
          (1 / (2 : ℝ) ^ m) * (M / m) * ((2 : ℝ) ^ m * Real.sqrt m) := by
        gcongr
    _ = (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, sSup ((a σ) '' G) + M / Real.sqrt m := by
        congr 1
        have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmpos.le
        have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hmpos
        field_simp
        rw [Real.sq_sqrt hmpos.le]
