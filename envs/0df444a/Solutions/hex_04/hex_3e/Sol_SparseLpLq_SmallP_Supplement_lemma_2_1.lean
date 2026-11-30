-- Prove2me | solution 1 for SparseLpLq.SmallP.Supplement.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:38.715598+00:00
-- url     : https://prove2.me/submissions/3c72fb65-0b98-46f7-8970-7b483cb58c9e

import Mathlib
import Definitions.hex_70.hex_5c.Def_SparseLpLq_SmallP_Setting

open scoped ENNReal Matrix

open SparseLpLq
open SparseLpLq.SmallP

open SparseLpLq.SmallP
theorem solution {n : ℕ} (q : ℝ≥0∞) (hq : 1 ≤ q) (x : Fin n → ℝ) :
    (n : ℝ) ^ (min ((q⁻¹).toReal - 1 / 2) 0) * qNorm 2 x ≤ qNorm q x ∧
      qNorm q x ≤ (n : ℝ) ^ (max ((q⁻¹).toReal - 1 / 2) 0) * qNorm 2 x := by
        classical
        set a : Fin n → ℝ := fun i => |x i| with ha_def
        have ha : ∀ i, 0 ≤ a i := fun i => abs_nonneg _
        have hmono : ∀ p s : ℝ, 0 < p → p ≤ s →
            (∑ i, a i ^ s) ^ (1 / s) ≤ (∑ i, a i ^ p) ^ (1 / p) := by
          intro p s hp hps
          have hs : 0 < s := lt_of_lt_of_le hp hps
          have key : ∀ t : Finset (Fin n),
              (∑ i ∈ t, a i ^ s) ^ (1 / s) ≤ (∑ i ∈ t, a i ^ p) ^ (1 / p) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp [Real.zero_rpow, hp.ne', hs.ne']
            | insert j t hj ih =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj]
              have hS : 0 ≤ ∑ i ∈ t, a i ^ s :=
                Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
              have hP : 0 ≤ ∑ i ∈ t, a i ^ p :=
                Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
              set F := (∑ i ∈ t, a i ^ s) ^ (1 / s) with hF
              set G := (∑ i ∈ t, a i ^ p) ^ (1 / p) with hG
              have hF0 : 0 ≤ F := Real.rpow_nonneg hS _
              have hFs : F ^ s = ∑ i ∈ t, a i ^ s := by
                rw [hF, ← Real.rpow_mul hS, one_div_mul_cancel hs.ne', Real.rpow_one]
              have hGp : G ^ p = ∑ i ∈ t, a i ^ p := by
                rw [hG, ← Real.rpow_mul hP, one_div_mul_cancel hp.ne', Real.rpow_one]
              calc (a j ^ s + ∑ i ∈ t, a i ^ s) ^ (1 / s) = (a j ^ s + F ^ s) ^ (1 / s) := by
                    rw [hFs]
                _ ≤ (a j ^ p + F ^ p) ^ (1 / p) := Real.rpow_add_rpow_le (ha j) hF0 hp hps
                _ ≤ (a j ^ p + G ^ p) ^ (1 / p) := by
                    apply Real.rpow_le_rpow
                    · exact add_nonneg (Real.rpow_nonneg (ha j) _) (Real.rpow_nonneg hF0 _)
                    · exact add_le_add_right (Real.rpow_le_rpow hF0 ih hp.le) _
                    · positivity
                _ = _ := by rw [hGp]
          exact key Finset.univ
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have hhold : ∀ p s : ℝ, 0 < p → p ≤ s →
            (∑ i, a i ^ p) ^ (1 / p) ≤ (n:ℝ) ^ (1 / p - 1 / s) * (∑ i, a i ^ s) ^ (1 / s) := by
          intro p s hp hps
          have hs : 0 < s := lt_of_lt_of_le hp hps
          have ht : 1 ≤ s / p := by rw [le_div_iff₀ hp]; linarith
          have h1 := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ ht (fun _ => (1:ℝ))
            (fun i => a i ^ p) (fun _ => zero_le_one) (fun i => Real.rpow_nonneg (ha i) _)
          have h2 : ∀ i, (a i ^ p) ^ (s / p) = a i ^ s := fun i => by
            rw [← Real.rpow_mul (ha i), mul_div_cancel₀ _ hp.ne']
          simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, h2] at h1
          have hS : 0 ≤ ∑ i, a i ^ s := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
          have hP : 0 ≤ ∑ i, a i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
          calc (∑ i, a i ^ p) ^ (1 / p)
              ≤ ((n:ℝ) ^ (1 - (s / p)⁻¹) * (∑ i, a i ^ s) ^ (s / p)⁻¹) ^ (1 / p) :=
                Real.rpow_le_rpow hP h1 (by positivity)
            _ = _ := by
              rw [Real.mul_rpow (Real.rpow_nonneg hn _) (Real.rpow_nonneg hS _), ← Real.rpow_mul hn,
                ← Real.rpow_mul hS]
              congr 2
              · field_simp
              · field_simp
        have hN : ∀ r : ℝ≥0∞, 1 ≤ r → 0 < r.toReal →
            qNorm r x = (∑ i, a i ^ r.toReal) ^ (1 / r.toReal) := by
          intro r hr1 hr
          have : Fact (1 ≤ r) := ⟨hr1⟩
          unfold qNorm
          rw [PiLp.norm_eq_sum hr]
          simp [a, Real.norm_eq_abs]
        have hN2 : qNorm 2 x = (∑ i, a i ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
          rw [hN 2 (by norm_num) (by simp)]; simp
        have hcoord : ∀ r : ℝ≥0∞, 1 ≤ r → ∀ i, |x i| ≤ qNorm r x := by
          intro r hr1 i
          have : Fact (1 ≤ r) := ⟨hr1⟩
          have := PiLp.norm_apply_le (WithLp.toLp r x : PiLp r (fun _ : Fin n => ℝ)) i
          simpa [qNorm, Real.norm_eq_abs] using this
        have hN2nn : 0 ≤ qNorm 2 x := by
          rw [hN2]; exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _) _
        rcases eq_or_ne q ⊤ with rfl | hqt
        · -- q = ⊤
          have hTop : qNorm ⊤ x = ‖x‖ := by
            unfold qNorm; exact PiLp.norm_toLp x
          simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_sub]
          have e1 : min (-(1 / 2 : ℝ)) 0 = -(1/2) := by norm_num
          have e2 : max (-(1 / 2 : ℝ)) 0 = 0 := by norm_num
          rw [e1, e2, Real.rpow_zero, one_mul, hTop]
          constructor
          · rcases Nat.eq_zero_or_pos n with hn0 | hn0
            · subst hn0
              rw [Nat.cast_zero, Real.zero_rpow (by norm_num), zero_mul]
              exact norm_nonneg _
            · have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr hn0
              set M := ‖x‖ with hM
              have hM0 : 0 ≤ M := norm_nonneg _
              have haM : ∀ i, a i ≤ M := fun i => by
                simpa [a, Real.norm_eq_abs] using norm_le_pi_norm x i
              have hsum : ∑ i, a i ^ (2:ℝ) ≤ (n:ℝ) * M ^ (2:ℝ) := by
                calc ∑ i, a i ^ (2:ℝ) ≤ ∑ _i : Fin n, M ^ (2:ℝ) :=
                      Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (ha i) (haM i) (by norm_num)
                  _ = (n:ℝ) * M ^ (2:ℝ) := by simp
              have hb : qNorm 2 x ≤ (n:ℝ) ^ (1/2:ℝ) * M := by
                rw [hN2]
                calc (∑ i, a i ^ (2:ℝ)) ^ (1 / (2:ℝ)) ≤ ((n:ℝ) * M ^ (2:ℝ)) ^ (1 / (2:ℝ)) :=
                      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _) hsum
                        (by norm_num)
                  _ = (n:ℝ) ^ (1/2:ℝ) * M := by
                      rw [Real.mul_rpow hn (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0]
                      norm_num
              calc (n:ℝ) ^ (-(1/2:ℝ)) * qNorm 2 x ≤ (n:ℝ) ^ (-(1/2:ℝ)) * ((n:ℝ) ^ (1/2:ℝ) * M) :=
                    mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hn _)
                _ = M := by
                    rw [← mul_assoc, ← Real.rpow_add hnpos]; norm_num
          · rw [pi_norm_le_iff_of_nonneg hN2nn]
            intro i
            simpa [Real.norm_eq_abs] using hcoord 2 (by norm_num) i
        · -- finite q
          set p := q.toReal with hp_def
          have hp1 : 1 ≤ p := by
            have := ENNReal.toReal_mono hqt hq
            simpa using this
          have hp0 : 0 < p := by linarith
          have hinv : (q⁻¹).toReal = 1 / p := by rw [ENNReal.toReal_inv, one_div]
          rw [hinv, hN q hq hp0, hN2]
          have hNp : 0 ≤ (∑ i, a i ^ p) ^ (1 / p) :=
            Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _) _
          have hN2' : 0 ≤ (∑ i, a i ^ (2:ℝ)) ^ (1 / (2:ℝ)) :=
            Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _) _
          rcases le_total p 2 with hp2 | hp2
          · have e1 : min (1 / p - 1 / 2) 0 = 0 := by
              apply min_eq_right
              rw [sub_nonneg]; exact one_div_le_one_div_of_le hp0 hp2
            have e2 : max (1 / p - 1 / 2) 0 = 1 / p - 1 / 2 := by
              apply max_eq_left
              rw [sub_nonneg]; exact one_div_le_one_div_of_le hp0 hp2
            rw [e1, e2, Real.rpow_zero, one_mul]
            exact ⟨hmono p 2 hp0 hp2, hhold p 2 hp0 hp2⟩
          · have e1 : min (1 / p - 1 / 2) 0 = 1 / p - 1 / 2 := by
              apply min_eq_left
              rw [sub_nonpos]; exact one_div_le_one_div_of_le (by norm_num) hp2
            have e2 : max (1 / p - 1 / 2) 0 = 0 := by
              apply max_eq_right
              rw [sub_nonpos]; exact one_div_le_one_div_of_le (by norm_num) hp2
            rw [e1, e2, Real.rpow_zero, one_mul]
            refine ⟨?_, hmono 2 p (by norm_num) hp2⟩
            rcases Nat.eq_zero_or_pos n with hn0 | hn0
            · subst hn0
              simp only [Finset.univ_eq_empty, Finset.sum_empty]
              rw [Real.zero_rpow (by norm_num), mul_zero]
              exact hNp
            · have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr hn0
              have h := hhold 2 p (by norm_num) hp2
              calc (n:ℝ) ^ (1 / p - 1 / 2) * (∑ i, a i ^ (2:ℝ)) ^ (1 / (2:ℝ))
                  ≤ (n:ℝ) ^ (1 / p - 1 / 2) *
                      ((n:ℝ) ^ (1 / 2 - 1 / p) * (∑ i, a i ^ p) ^ (1 / p)) :=
                    mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn _)
                _ = (∑ i, a i ^ p) ^ (1 / p) := by
                    rw [← mul_assoc, ← Real.rpow_add hnpos]; norm_num
