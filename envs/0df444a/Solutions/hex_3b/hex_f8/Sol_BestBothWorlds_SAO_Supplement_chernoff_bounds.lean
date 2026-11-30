-- Prove2me | solution 1 for BestBothWorlds.SAO.Supplement.chernoff_bounds
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:47.585106+00:00
-- url     : https://prove2.me/submissions/260e5a86-24b5-49e5-b846-7e0f13aa5f5a

import Mathlib

open MeasureTheory ProbabilityTheory


/-- Theorem 3.2 (Chernoff Bounds), Bubeck--Slivkins, arXiv:1202.4473v1, p. 7,
eq. (4). The `n` summands are mutually independent and need not have the same law.
`Fin n` relabels the paper's indices `1, ..., n`; `S` is the sum, not the average.
Measurability and the pointwise `[0,1]` bounds imply integrability of every summand
and of `S` on the probability space, so the expectation has no default-value case.
The statement includes `n = 0` and mean zero, and both inequalities are strict. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ)
    (hmeas : ∀ t, Measurable (X t))
    (hind : iIndepFun X P)
    (hbound : ∀ t ω, X t ω ∈ Set.Icc (0 : ℝ) 1)
    (C : ℝ) (hC : 1 < C) :
    let S : Ω → ℝ := fun ω => ∑ t, X t ω
    let μ : ℝ := ∫ ω, S ω ∂P
    P.real {ω | C * max 1 (Real.sqrt μ) < |S ω - μ|} <
      2 * Real.exp (-C / 3) := by
        classical
        let S : Ω → ℝ := fun ω => ∑ t, X t ω
        let μ : ℝ := ∫ ω, S ω ∂P
        change P.real {ω | C * max 1 (Real.sqrt μ) < |S ω - μ|} <
          2 * Real.exp (-C / 3)
        have hi (i : Fin n) : Integrable (X i) P :=
          Integrable.of_mem_Icc 0 1 (hmeas i).aemeasurable (ae_of_all _ (hbound i))
        have hSm : Measurable S := by
          dsimp [S]
          fun_prop
        have hSi : Integrable S P := by
          exact integrable_finsetSum _ (fun i _ => hi i)
        have hSnonneg (ω : Ω) : 0 ≤ S ω :=
          Finset.sum_nonneg (fun i _ => (hbound i ω).1)
        have hμ : 0 ≤ μ := integral_nonneg hSnonneg
        have hμsum : μ = ∑ i, ∫ ω, X i ω ∂P := by
          exact integral_finsetSum _ (fun i _ => hi i)
        have hquad (t x : ℝ) (ht : |t| ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
            Real.exp (t * x) ≤ 1 + (t + t ^ 2) * x := by
          have habs : |t * x| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hx.1]
            exact (mul_le_mul ht hx.2 hx.1 (by norm_num)).trans (by norm_num)
          have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
          have hxx : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
          have ht2 := mul_le_mul_of_nonneg_left hxx (sq_nonneg t)
          nlinarith [sq_nonneg (t * x)]
        have hmgfi (i : Fin n) (t : ℝ) (ht : |t| ≤ 1) :
            mgf (X i) P t ≤ Real.exp ((t + t ^ 2) * ∫ ω, X i ω ∂P) := by
          have he : Integrable (fun ω => Real.exp (t * X i ω)) P :=
            integrable_exp_mul_of_mem_Icc (hmeas i).aemeasurable (ae_of_all _ (hbound i))
          calc
            mgf (X i) P t ≤ ∫ ω, (1 + (t + t ^ 2) * X i ω) ∂P := by
              exact integral_mono he ((integrable_const 1).add ((hi i).const_mul _))
                (fun ω => hquad t (X i ω) ht (hbound i ω))
            _ = 1 + (t + t ^ 2) * ∫ ω, X i ω ∂P := by
              rw [integral_add (integrable_const 1) ((hi i).const_mul _), integral_const,
                integral_const_mul]
              simp
            _ ≤ Real.exp ((t + t ^ 2) * ∫ ω, X i ω ∂P) := by
              simpa only [add_comm] using Real.add_one_le_exp ((t + t ^ 2) * ∫ ω, X i ω ∂P)
        have hmgfS (t : ℝ) (ht : |t| ≤ 1) :
            mgf S P t ≤ Real.exp ((t + t ^ 2) * μ) := by
          have heq : mgf S P t = ∏ i, mgf (X i) P t := by
            have hs : (∑ i, X i) = S := by ext ω; simp [S]
            rw [← hs]
            exact hind.mgf_sum hmeas Finset.univ
          rw [heq, hμsum, Finset.mul_sum]
          calc
            (∏ i, mgf (X i) P t) ≤ ∏ i, Real.exp ((t + t ^ 2) * ∫ ω, X i ω ∂P) := by
              exact Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmgfi i t ht)
            _ = Real.exp (∑ i, (t + t ^ 2) * ∫ ω, X i ω ∂P) := by
              rw [Real.exp_sum]
        let Y : Ω → ℝ := fun ω => S ω - μ
        have hmgfY (t : ℝ) (ht : |t| ≤ 1) : mgf Y P t ≤ Real.exp (t ^ 2 * μ) := by
          have heq : mgf Y P t = mgf S P t * Real.exp (t * (-μ)) := by
            simpa [Y, sub_eq_add_neg] using mgf_add_const (X := S) (μ := P) (t := t) (-μ)
          rw [heq]
          calc
            mgf S P t * Real.exp (t * (-μ)) ≤
                Real.exp ((t + t ^ 2) * μ) * Real.exp (t * (-μ)) := by
              exact mul_le_mul_of_nonneg_right (hmgfS t ht) (Real.exp_nonneg _)
            _ = Real.exp (t ^ 2 * μ) := by rw [← Real.exp_add]; congr 1; ring
        have hsmall : 1 < 2 * Real.exp (-(1 / 2 : ℝ)) := by
          have hb : Real.exp (1 / 2 : ℝ) < 2 := by
            have hb := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 2 : ℝ))
              (by norm_num) (by norm_num)
            norm_num at hb ⊢
            exact hb
          rw [Real.exp_neg]
          exact (lt_div_iff₀ (Real.exp_pos _)).2 (by simpa using hb)
        by_cases hCl : C ≤ 3 / 2
        · have hp : P.real {ω | C * max 1 (Real.sqrt μ) < |S ω - μ|} ≤ 1 := by
            calc
              _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
              _ = 1 := by simp
          refine hp.trans_lt (hsmall.trans_le ?_)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          linarith
        have hCl : 3 / 2 < C := lt_of_not_ge hCl
        let a : ℝ := max 1 (Real.sqrt μ)
        have ha : 1 ≤ a := le_max_left _ _
        have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
        have hμa : μ ≤ a ^ 2 := by
          have hs : Real.sqrt μ ≤ a := le_max_right _ _
          nlinarith [Real.sq_sqrt hμ, Real.sqrt_nonneg μ]
        let r : ℝ := a⁻¹
        have hr0 : 0 < r := inv_pos.mpr ha0
        have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ ha
        have hra : r * a = 1 := inv_mul_cancel₀ ha0.ne'
        have hμr : r ^ 2 * μ ≤ 1 := by
          calc
            r ^ 2 * μ ≤ r ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hμa (sq_nonneg r)
            _ = 1 := by rw [← mul_pow, hra]; norm_num
        have hSb (ω : Ω) : S ω ≤ n := by
          calc
            S ω ≤ ∑ i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hbound i ω).2)
            _ = n := by simp
        have hYi (t : ℝ) : Integrable (fun ω => Real.exp (t * Y ω)) P := by
          apply integrable_exp_mul_of_mem_Icc (a := -μ) (b := (n : ℝ) - μ)
            (hSm.sub_const μ).aemeasurable
          exact ae_of_all _ (fun ω => ⟨by linarith [hSnonneg ω],
            by linarith [hSb ω]⟩)
        have hupper : P.real {ω | C * a ≤ Y ω} ≤ Real.exp (1 - C) := by
          calc
            _ ≤ Real.exp (-r * (C * a)) * mgf Y P r :=
              measure_ge_le_exp_mul_mgf (C * a) hr0.le (hYi r)
            _ ≤ Real.exp (-r * (C * a)) * Real.exp (r ^ 2 * μ) := by
              exact mul_le_mul_of_nonneg_left (hmgfY r (by rw [abs_of_pos hr0]; exact hr1))
                (Real.exp_nonneg _)
            _ = Real.exp (-C + r ^ 2 * μ) := by
              rw [← Real.exp_add]
              congr 1
              have he : -r * (C * a) = -C := by nlinarith [hra]
              rw [he]
            _ ≤ Real.exp (1 - C) := Real.exp_le_exp.mpr (by linarith)
        have hlower : P.real {ω | Y ω ≤ -(C * a)} ≤ Real.exp (1 - C) := by
          calc
            _ ≤ Real.exp (-(-r) * (-(C * a))) * mgf Y P (-r) :=
              measure_le_le_exp_mul_mgf (-(C * a)) (by linarith) (hYi (-r))
            _ ≤ Real.exp (-(-r) * (-(C * a))) * Real.exp ((-r) ^ 2 * μ) := by
              exact mul_le_mul_of_nonneg_left (hmgfY (-r) (by rw [abs_neg, abs_of_pos hr0]; exact hr1))
                (Real.exp_nonneg _)
            _ = Real.exp (-C + r ^ 2 * μ) := by
              rw [← Real.exp_add]
              congr 1
              nlinarith [hra]
            _ ≤ Real.exp (1 - C) := Real.exp_le_exp.mpr (by linarith)
        have htail : P.real {ω | C * a < |Y ω|} ≤ 2 * Real.exp (1 - C) := by
          calc
            _ ≤ P.real ({ω | C * a ≤ Y ω} ∪ {ω | Y ω ≤ -(C * a)}) := by
              refine measureReal_mono ?_
              intro ω hω
              change C * a < |Y ω| at hω
              rcases lt_abs.mp hω with h | h
              · exact Or.inl h.le
              · exact Or.inr (show Y ω ≤ -(C * a) by linarith)
            _ ≤ P.real {ω | C * a ≤ Y ω} + P.real {ω | Y ω ≤ -(C * a)} :=
              measureReal_union_le _ _
            _ ≤ 2 * Real.exp (1 - C) := by linarith [hupper, hlower]
        exact htail.trans_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num))
