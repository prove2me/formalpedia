-- Prove2me | solution 1 for RelaxedIndexability.Supplement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:19:55.689164+00:00
-- url     : https://prove2.me/submissions/e88f3ac2-1848-4178-9429-e6ca822aedbb

import Mathlib
import Definitions.hex_2d.hex_5b.Def_RelaxedIndexability_Supplement_optimalValue

open Matrix
open scoped NNReal

open RelaxedIndexability
open RelaxedIndexability.Supplement

/-- **Lemma 1** (Liu, arXiv:2107.11939v4, Lemma 1, p.13; proof EC.1, pp.ec1–ec4). The optimal value
`V_{β,m}(ω)` of the single-armed bandit with subsidy is

1. for every `m`, convex in `ω` on the belief simplex;
2. Lipschitz continuous in `ω` on the simplex, with a constant independent of `m`;
3. for every `ω` in the simplex, convex in `m`;
4. Lipschitz continuous in `m`, with a constant independent of `ω`.

**Formalization Note.** Convexity is separate in the two variables, as proved in EC.1; joint
convexity is not claimed. The constants may depend on `β`, `P` and `B`. The norm on beliefs is the
maximum norm of `Fin K → ℝ` (the paper uses the equivalent ℓ¹ norm). -/
theorem solution {K : ℕ} (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) :
    (∀ m : ℝ, ConvexOn ℝ (stdSimplex ℝ (Fin K)) (fun ω => optimalValue β P B m ω)) ∧
    (∃ C : ℝ≥0, ∀ m : ℝ,
      LipschitzOnWith C (fun ω => optimalValue β P B m ω) (stdSimplex ℝ (Fin K))) ∧
    (∀ ω ∈ stdSimplex ℝ (Fin K), ConvexOn ℝ Set.univ (fun m => optimalValue β P B m ω)) ∧
    (∃ C : ℝ≥0, ∀ ω ∈ stdSimplex ℝ (Fin K),
      LipschitzWith C (fun m => optimalValue β P B m ω)) := by
        have h1b : 0 < 1 - β := by linarith
        have hPk : ∀ k, P k ∈ stdSimplex ℝ (Fin K) := fun k =>
          ⟨fun j => hP.1 k j, sum_row_of_mem_rowStochastic hP k⟩
        have hxP : ∀ x ∈ stdSimplex ℝ (Fin K), x ᵥ* P ∈ stdSimplex ℝ (Fin K) := by
          intro x hx
          refine ⟨nonneg_vecMul_of_mem_rowStochastic hP hx.1, ?_⟩
          have := vecMul_dotProduct_one_eq_one_rowStochastic hP (x := x) (by
            simpa [dotProduct] using hx.2)
          simpa [dotProduct] using this
        set b : ℝ := ∑ k, |B k| with hb
        have hbk : ∀ k, |B k| ≤ b := fun k =>
          Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        have hb0 : 0 ≤ b := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hxle1 : ∀ x ∈ stdSimplex ℝ (Fin K), ∀ k, x k ≤ 1 := by
          intro x hx k
          rw [← hx.2]
          exact Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ k)
        have hxB : ∀ x ∈ stdSimplex ℝ (Fin K), |x ⬝ᵥ B| ≤ b := by
          intro x hx
          unfold dotProduct
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (hx.1 k)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hxle1 x hx k)
        -- convex combination with weights x k of a bounded quantity
        have hwsum : ∀ x ∈ stdSimplex ℝ (Fin K), ∀ (f : Fin K → ℝ) (c : ℝ), (∀ k, |f k| ≤ c) →
            |∑ k, x k * f k| ≤ c := by
          intro x hx f c hf
          calc |∑ k, x k * f k| ≤ ∑ k, x k * c := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [abs_mul, abs_of_nonneg (hx.1 k)]
                exact mul_le_mul_of_nonneg_left (hf k) (hx.1 k)
            _ = c := by rw [← Finset.sum_mul, hx.2, one_mul]
        have hU : ∀ (m : ℝ) (n : ℕ) (π : Policy K) (x : Fin K → ℝ),
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) (n+1) π x =
            if π [] then
              x ⬝ᵥ B + β * ∑ k, x k * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n
                (fun h => π (some k :: h)) (P k)
            else
              m + β * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n
                (fun h => π (none :: h)) (x ᵥ* P) := fun _ _ _ _ => rfl
        have hBd : ∀ m : ℝ, ∀ n π, ∀ x ∈ stdSimplex ℝ (Fin K),
            |historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π x| ≤ (b + |m|) / (1 - β) := by
          intro m n
          have hM : 0 ≤ (b + |m|) / (1 - β) := div_nonneg (by positivity) h1b.le
          induction n with
          | zero => intro π x _; simp [historyHorizonValue, hM]
          | succ n ih =>
            intro π x hx
            have key : b + |m| + β * ((b + |m|) / (1 - β)) = (b + |m|) / (1 - β) := by
              field_simp; ring
            rw [hU]
            split_ifs
            · calc _ ≤ |x ⬝ᵥ B| + |β * ∑ k, x k * historyHorizonValue β P (fun y => y ⬝ᵥ B)
                      (fun _ => m) n (fun h => π (some k :: h)) (P k)| := abs_add_le _ _
                _ ≤ b + |m| + β * ((b + |m|) / (1 - β)) := by
                  rw [abs_mul, abs_of_pos hβ0]
                  have := hwsum x hx _ _ (fun k => ih (fun h => π (some k :: h)) (P k) (hPk k))
                  have := hxB x hx
                  nlinarith [abs_nonneg m]
                _ = _ := key
            · calc _ ≤ |m| + |β * historyHorizonValue β P (fun y => y ⬝ᵥ B)
                      (fun _ => m) n (fun h => π (none :: h)) (x ᵥ* P)| := abs_add_le _ _
                _ ≤ b + |m| + β * ((b + |m|) / (1 - β)) := by
                  rw [abs_mul, abs_of_pos hβ0]
                  have := ih (fun h => π (none :: h)) (x ᵥ* P) (hxP x hx)
                  nlinarith
                _ = _ := key
        have hCau : ∀ m : ℝ, ∀ n π, ∀ x ∈ stdSimplex ℝ (Fin K),
            |historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) (n+1) π x -
              historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π x| ≤ (b + |m|) * β ^ n := by
          intro m n
          induction n with
          | zero =>
            intro π x hx
            simp only [historyHorizonValue, pow_zero, mul_one, sub_zero, mul_zero,
              Finset.sum_const_zero, add_zero]
            split_ifs
            · linarith [hxB x hx, abs_nonneg m]
            · linarith [hxB x hx]
          | succ n ih =>
            intro π x hx
            rw [hU m (n+1) π x, hU m n π x]
            split_ifs
            · rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hβ0]
              simp_rw [← mul_sub]
              have := hwsum x hx _ _ (fun k => ih (fun h => π (some k :: h)) (P k) (hPk k))
              rw [pow_succ]
              nlinarith
            · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hβ0]
              have := ih (fun h => π (none :: h)) (x ᵥ* P) (hxP x hx)
              rw [pow_succ]
              nlinarith
        have hTend : ∀ m : ℝ, ∀ π, ∀ x ∈ stdSimplex ℝ (Fin K),
            Filter.Tendsto (fun n => historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π x)
              Filter.atTop (nhds (subsidyValue β P B m π x)) := by
          intro m π x hx
          apply tendsto_nhds_limUnder
          apply cauchySeq_tendsto_of_complete
          refine cauchySeq_of_le_geometric β (b + |m|) hβ1 (fun n => ?_)
          rw [Real.dist_eq, abs_sub_comm]
          exact hCau m n π x hx
        have hAffx : ∀ (m : ℝ) (n : ℕ) (π : Policy K) (x y : Fin K → ℝ) (a c : ℝ), a + c = 1 →
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π (a • x + c • y) =
            a * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π x +
            c * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π y := by
          intro m n
          induction n with
          | zero => intro π x y a c _; simp [historyHorizonValue]
          | succ n ih =>
            intro π x y a c hac
            rw [hU, hU, hU]
            split_ifs
            · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
                mul_assoc, ← Finset.mul_sum]
              ring
            · rw [add_vecMul, smul_vecMul, smul_vecMul, ih _ _ _ _ _ hac]
              linear_combination (-m) * hac
        have hAffm : ∀ (n : ℕ) (π : Policy K) (x : Fin K → ℝ) (m1 m2 a c : ℝ), a + c = 1 →
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => a * m1 + c * m2) n π x =
            a * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m1) n π x +
            c * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m2) n π x := by
          intro n
          induction n with
          | zero => intro π x m1 m2 a c _; simp [historyHorizonValue]
          | succ n ih =>
            intro π x m1 m2 a c hac
            rw [hU, hU, hU]
            split_ifs
            · simp only [ih _ _ _ _ _ _ hac]
              simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ c,
                ← Finset.mul_sum]
              linear_combination (-(x ⬝ᵥ B)) * hac
            · rw [ih _ _ _ _ _ _ hac]
              ring
        have hLipm : ∀ (n : ℕ) (π : Policy K) (x : Fin K → ℝ), x ∈ stdSimplex ℝ (Fin K) →
            ∀ m1 m2 : ℝ,
            |historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m1) n π x -
              historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m2) n π x| ≤ |m1 - m2| / (1 - β) := by
          intro n
          induction n with
          | zero => intro π x _ m1 m2; simp [historyHorizonValue]; positivity
          | succ n ih =>
            intro π x hx m1 m2
            have key : |m1 - m2| + β * (|m1 - m2| / (1 - β)) = |m1 - m2| / (1 - β) := by
              field_simp; ring
            have hM : 0 ≤ |m1 - m2| / (1 - β) := div_nonneg (abs_nonneg _) h1b.le
            rw [hU, hU]
            split_ifs
            · rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hβ0]
              simp_rw [← mul_sub]
              have := hwsum x hx _ _ (fun k => ih (fun h => π (some k :: h)) (P k) (hPk k) m1 m2)
              nlinarith [abs_nonneg (m1 - m2)]
            · have := ih (fun h => π (none :: h)) (x ᵥ* P) (hxP x hx) m1 m2
              calc _ = |(m1 - m2) + β * (historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m1) n
                      (fun h => π (none :: h)) (x ᵥ* P) - historyHorizonValue β P (fun y => y ⬝ᵥ B)
                      (fun _ => m2) n (fun h => π (none :: h)) (x ᵥ* P))| := by ring_nf
                _ ≤ |m1 - m2| + |β * _| := abs_add_le _ _
                _ ≤ |m1 - m2| + β * (|m1 - m2| / (1 - β)) := by
                  rw [abs_mul, abs_of_pos hβ0]; nlinarith
                _ = _ := key
        have hl1P : ∀ x y : Fin K → ℝ, ∑ j, |(x ᵥ* P) j - (y ᵥ* P) j| ≤ ∑ k, |x k - y k| := by
          intro x y
          calc ∑ j, |(x ᵥ* P) j - (y ᵥ* P) j| = ∑ j, |∑ k, (x k - y k) * P k j| := by
                simp only [vecMul, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
            _ ≤ ∑ j, ∑ k, |x k - y k| * P k j := by
                refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun k _ => ?_)
                rw [abs_mul, abs_of_nonneg (hP.1 k j)]
            _ = ∑ k, |x k - y k| := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.mul_sum, sum_row_of_mem_rowStochastic hP k, mul_one]
        have hLipx : ∀ (m : ℝ) (n : ℕ) (π : Policy K) (x y : Fin K → ℝ),
            |historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π x -
              historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π y| ≤
              (b + |m|) / (1 - β) * ∑ k, |x k - y k| := by
          intro m n
          have hM : 0 ≤ (b + |m|) / (1 - β) := div_nonneg (by positivity) h1b.le
          have hl0 : ∀ x y : Fin K → ℝ, 0 ≤ ∑ k, |x k - y k| :=
            fun x y => Finset.sum_nonneg fun _ _ => abs_nonneg _
          induction n with
          | zero => intro π x y; simp [historyHorizonValue]; exact mul_nonneg hM (hl0 x y)
          | succ n ih =>
            intro π x y
            rw [hU, hU]
            split_ifs
            · set h : Fin K → ℝ := fun k => historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n
                (fun h => π (some k :: h)) (P k) with hh
              have hhb : ∀ k, |h k| ≤ (b + |m|) / (1 - β) := fun k =>
                hBd m n (fun h => π (some k :: h)) (P k) (hPk k)
              have e : x ⬝ᵥ B + β * ∑ k, x k * h k - (y ⬝ᵥ B + β * ∑ k, y k * h k) =
                  ∑ k, (x k - y k) * (B k + β * h k) := by
                simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
                  ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                ring
              rw [e]
              have hk : ∀ k, |B k + β * h k| ≤ (b + |m|) / (1 - β) := by
                intro k
                have key : b + β * ((b + |m|) / (1 - β)) ≤ (b + |m|) / (1 - β) := by
                  rw [le_div_iff₀ h1b]
                  have : β * ((b + |m|) / (1 - β)) * (1 - β) = β * (b + |m|) := by field_simp
                  nlinarith [abs_nonneg m]
                calc |B k + β * h k| ≤ |B k| + |β * h k| := abs_add_le _ _
                  _ ≤ b + β * ((b + |m|) / (1 - β)) := by
                    rw [abs_mul, abs_of_pos hβ0]
                    have := hhb k; have := hbk k; nlinarith
                  _ ≤ _ := key
              calc |∑ k, (x k - y k) * (B k + β * h k)| ≤ ∑ k, |x k - y k| * ((b + |m|) / (1 - β)) := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hk k) (abs_nonneg _)
                _ = _ := by rw [← Finset.sum_mul, mul_comm]
            · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hβ0]
              have := ih (fun h => π (none :: h)) (x ᵥ* P) (y ᵥ* P)
              have h2 := hl1P x y
              have h3 := mul_le_mul_of_nonneg_left h2 hM
              have h4 := mul_le_mul_of_nonneg_left (this.trans h3) hβ0.le
              have h5 := mul_nonneg hM (hl0 x y)
              nlinarith
        have hPas1 : ∀ (m : ℝ) (n : ℕ) (x y : Fin K → ℝ),
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => false) x =
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => false) y := by
          intro m n
          induction n with
          | zero => intro x y; rfl
          | succ n ih =>
            intro x y
            rw [hU, hU]
            simp only [Bool.false_eq_true, if_false]
            rw [ih (x ᵥ* P) (y ᵥ* P)]
        have hPas2 : ∀ m : ℝ, b ≤ m → ∀ (n : ℕ) (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π x ≤
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => false) x := by
          intro m hm n
          induction n with
          | zero => intro π x _; exact le_refl _
          | succ n ih =>
            intro π x hx
            rw [hU m n π x, hU m n (fun _ => false) x]
            simp only [Bool.false_eq_true, if_false]
            split_ifs
            · have h1 : x ⬝ᵥ B ≤ m := (le_abs_self _).trans ((hxB x hx).trans hm)
              have h2 : ∑ k, x k * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n
                  (fun h => π (some k :: h)) (P k) ≤
                  historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => false) (x ᵥ* P) :=
                calc _ ≤ ∑ k, x k * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n
                      (fun _ => false) (x ᵥ* P) :=
                      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
                        ((ih _ (P k) (hPk k)).trans (le_of_eq (hPas1 m n _ _))) (hx.1 k))
                  _ = _ := by rw [← Finset.sum_mul, hx.2, one_mul]
              nlinarith
            · have := ih (fun h => π (none :: h)) (x ᵥ* P) (hxP x hx)
              nlinarith
        have hAct1 : ∀ (m : ℝ) (n : ℕ), ∃ c : Fin K → ℝ, ∀ x,
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => true) x = x ⬝ᵥ c := by
          intro m n
          induction n with
          | zero => exact ⟨0, fun x => by simp [historyHorizonValue]⟩
          | succ n ih =>
            obtain ⟨c, hc⟩ := ih
            refine ⟨B + β • (P *ᵥ c), fun x => ?_⟩
            rw [hU]
            simp only [if_true, hc]
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            simp [dotProduct, mulVec]
        have hAct2 : ∀ (m : ℝ) (n : ℕ) (x : Fin K → ℝ),
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => true) (x ᵥ* P) =
            ∑ k, x k * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => true) (P k) := by
          intro m n x
          obtain ⟨c, hc⟩ := hAct1 m n
          simp only [hc]
          rw [← dotProduct_mulVec]
          simp [dotProduct, mulVec]
        have hAct3 : ∀ m : ℝ, m ≤ -b → ∀ (n : ℕ) (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n π x ≤
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => true) x := by
          intro m hm n
          induction n with
          | zero => intro π x _; exact le_refl _
          | succ n ih =>
            intro π x hx
            rw [hU m n π x, hU m n (fun _ => true) x]
            simp only [if_true]
            have h2 : ∀ π' : Policy K, ∑ k, x k * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n
                  (fun h => π' (some k :: h)) (P k) ≤
                  ∑ k, x k * historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n
                  (fun _ => true) (P k) := fun π' =>
              Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih _ (P k) (hPk k)) (hx.1 k))
            split_ifs
            · nlinarith [h2 π]
            · have h1 : m ≤ x ⬝ᵥ B := hm.trans (neg_le_of_abs_le (hxB x hx))
              have := ih (fun h => π (none :: h)) (x ᵥ* P) (hxP x hx)
              rw [hAct2] at this
              nlinarith
        have hAct4 : ∀ (m m' : ℝ) (n : ℕ) (x : Fin K → ℝ),
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m) n (fun _ => true) x =
            historyHorizonValue β P (fun y => y ⬝ᵥ B) (fun _ => m') n (fun _ => true) x := by
          intro m m' n
          induction n with
          | zero => intro x; rfl
          | succ n ih =>
            intro x
            rw [hU, hU]
            simp only [if_true, ih]
        have hVbd : ∀ (m : ℝ) (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
            |subsidyValue β P B m π x| ≤ (b + |m|) / (1 - β) := fun m π x hx =>
          le_of_tendsto' (hTend m π x hx).abs (fun n => hBd m n π x hx)
        have hVaffx : ∀ (m : ℝ) (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K), ∀ y ∈ stdSimplex ℝ (Fin K),
            ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a + c = 1 →
            subsidyValue β P B m π (a • x + c • y) =
              a * subsidyValue β P B m π x + c * subsidyValue β P B m π y := by
          intro m π x hx y hy a c ha hc hac
          have hmem : a • x + c • y ∈ stdSimplex ℝ (Fin K) := convex_stdSimplex ℝ (Fin K) hx hy ha hc hac
          refine tendsto_nhds_unique (hTend m π _ hmem) ?_
          refine (((hTend m π x hx).const_mul a).add ((hTend m π y hy).const_mul c)).congr ?_
          intro n
          exact (hAffx m n π x y a c hac).symm
        have hVaffm : ∀ (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K), ∀ m1 m2 a c : ℝ, a + c = 1 →
            subsidyValue β P B (a * m1 + c * m2) π x =
              a * subsidyValue β P B m1 π x + c * subsidyValue β P B m2 π x := by
          intro π x hx m1 m2 a c hac
          refine tendsto_nhds_unique (hTend _ π _ hx) ?_
          refine (((hTend m1 π x hx).const_mul a).add ((hTend m2 π x hx).const_mul c)).congr ?_
          intro n
          exact (hAffm n π x m1 m2 a c hac).symm
        have hVlipm : ∀ (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K), ∀ m1 m2 : ℝ,
            |subsidyValue β P B m1 π x - subsidyValue β P B m2 π x| ≤ |m1 - m2| / (1 - β) :=
          fun π x hx m1 m2 => le_of_tendsto' ((hTend m1 π x hx).sub (hTend m2 π x hx)).abs
            (fun n => hLipm n π x hx m1 m2)
        have hVlipx : ∀ (m : ℝ) (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K), ∀ y ∈ stdSimplex ℝ (Fin K),
            |subsidyValue β P B m π x - subsidyValue β P B m π y| ≤
              (b + |m|) / (1 - β) * ∑ k, |x k - y k| :=
          fun m π x hx y hy => le_of_tendsto' ((hTend m π x hx).sub (hTend m π y hy)).abs
            (fun n => hLipx m n π x y)
        have hVpas : ∀ m : ℝ, b ≤ m → ∀ (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
            subsidyValue β P B m π x ≤ subsidyValue β P B m (fun _ => false) x :=
          fun m hm π x hx => le_of_tendsto_of_tendsto' (hTend m π x hx) (hTend m _ x hx)
            (fun n => hPas2 m hm n π x hx)
        have hVpasc : ∀ m : ℝ, ∀ x y : Fin K → ℝ,
            subsidyValue β P B m (fun _ => false) x = subsidyValue β P B m (fun _ => false) y := by
          intro m x y
          simp only [subsidyValue, historyValue]
          congr 1
          funext n
          exact hPas1 m n x y
        have hVact : ∀ m : ℝ, m ≤ -b → ∀ (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
            subsidyValue β P B m π x ≤ subsidyValue β P B m (fun _ => true) x :=
          fun m hm π x hx => le_of_tendsto_of_tendsto' (hTend m π x hx) (hTend m _ x hx)
            (fun n => hAct3 m hm n π x hx)
        have hVactm : ∀ m m' : ℝ, ∀ x : Fin K → ℝ,
            subsidyValue β P B m (fun _ => true) x = subsidyValue β P B m' (fun _ => true) x := by
          intro m m' x
          simp only [subsidyValue, historyValue]
          congr 1
          funext n
          exact hAct4 m m' n x
        -- optimal value
        have hBdd : ∀ m : ℝ, ∀ x ∈ stdSimplex ℝ (Fin K),
            BddAbove (Set.range fun π : Policy K => subsidyValue β P B m π x) := by
          intro m x hx
          refine ⟨(b + |m|) / (1 - β), ?_⟩
          rintro _ ⟨π, rfl⟩
          exact (le_abs_self _).trans (hVbd m π x hx)
        have hOle : ∀ m : ℝ, ∀ x ∈ stdSimplex ℝ (Fin K), ∀ π : Policy K,
            subsidyValue β P B m π x ≤ optimalValue β P B m x :=
          fun m x hx π => le_ciSup (hBdd m x hx) π
        have hOge : ∀ m : ℝ, ∀ x : Fin K → ℝ, ∀ c : ℝ, (∀ π : Policy K, subsidyValue β P B m π x ≤ c) →
            optimalValue β P B m x ≤ c :=
          fun m x c h => ciSup_le h
        have hOdom : ∀ m : ℝ, ∀ x ∈ stdSimplex ℝ (Fin K), ∀ π0 : Policy K,
            (∀ π : Policy K, subsidyValue β P B m π x ≤ subsidyValue β P B m π0 x) →
            optimalValue β P B m x = subsidyValue β P B m π0 x :=
          fun m x hx π0 h => le_antisymm (hOge m x _ h) (hOle m x hx π0)
        have hl1d : ∀ x y : Fin K → ℝ, ∑ k, |x k - y k| ≤ K * dist x y := by
          intro x y
          calc ∑ k, |x k - y k| ≤ ∑ _k : Fin K, dist x y :=
                Finset.sum_le_sum fun k _ => by rw [← Real.dist_eq]; exact dist_le_pi_dist x y k
            _ = K * dist x y := by simp
        have hmid : ∀ m : ℝ, |m| ≤ b → ∀ x ∈ stdSimplex ℝ (Fin K), ∀ y ∈ stdSimplex ℝ (Fin K),
            optimalValue β P B m x ≤ optimalValue β P B m y + 2 * b / (1 - β) * ∑ k, |x k - y k| := by
          intro m hm x hx y hy
          apply hOge
          intro π
          have h1 := hVlipx m π x hx y hy
          have h2 := hOle m y hy π
          have h3 : (b + |m|) / (1 - β) ≤ 2 * b / (1 - β) :=
            div_le_div_of_nonneg_right (by linarith) h1b.le
          have h0 : (0:ℝ) ≤ ∑ k, |x k - y k| := Finset.sum_nonneg fun k _ => abs_nonneg (x k - y k)
          have h4 := mul_le_mul_of_nonneg_right h3 h0
          have h5 := le_abs_self (subsidyValue β P B m π x - subsidyValue β P B m π y)
          linarith
        have hall : ∀ m : ℝ, ∀ x ∈ stdSimplex ℝ (Fin K), ∀ y ∈ stdSimplex ℝ (Fin K),
            optimalValue β P B m x ≤ optimalValue β P B m y + 2 * b / (1 - β) * ∑ k, |x k - y k| := by
          intro m x hx y hy
          have hS : 0 ≤ 2 * b / (1 - β) * ∑ k, |x k - y k| :=
            mul_nonneg (div_nonneg (by linarith) h1b.le)
              (Finset.sum_nonneg fun (k : Fin K) _ => abs_nonneg (x k - y k))
          by_cases hm1 : b ≤ m
          · rw [hOdom m x hx _ (fun π => hVpas m hm1 π x hx), hOdom m y hy _ (fun π => hVpas m hm1 π y hy),
              hVpasc m x y]
            linarith
          by_cases hm2 : m ≤ -b
          · have e : ∀ z ∈ stdSimplex ℝ (Fin K), optimalValue β P B m z = optimalValue β P B (-b) z := by
              intro z hz
              rw [hOdom m z hz _ (fun π => hVact m hm2 π z hz),
                hOdom (-b) z hz _ (fun π => hVact (-b) le_rfl π z hz), hVactm m (-b) z]
            rw [e x hx, e y hy]
            exact hmid (-b) (by rw [abs_neg, abs_of_nonneg hb0]) x hx y hy
          · exact hmid m (abs_le.mpr ⟨by linarith, by linarith⟩) x hx y hy
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro m
          refine ⟨convex_stdSimplex ℝ (Fin K), fun x hx y hy a c ha hc hac => ?_⟩
          show optimalValue β P B m (a • x + c • y) ≤ a • optimalValue β P B m x + c • optimalValue β P B m y
          rw [smul_eq_mul, smul_eq_mul]
          apply hOge
          intro π
          rw [hVaffx m π x hx y hy a c ha hc hac]
          have := hOle m x hx π
          have := hOle m y hy π
          have := mul_le_mul_of_nonneg_left (hOle m x hx π) ha
          have := mul_le_mul_of_nonneg_left (hOle m y hy π) hc
          linarith
        · refine ⟨Real.toNNReal (K * (2 * b / (1 - β))), fun m => ?_⟩
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
          have hC : 0 ≤ (K : ℝ) * (2 * b / (1 - β)) :=
            mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) h1b.le)
          rw [Real.coe_toNNReal _ hC, Real.dist_eq]
          have h1 := hall m x hx y hy
          have h2 := hall m y hy x hx
          have h3 : ∑ k, |y k - x k| = ∑ k, |x k - y k| :=
            Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
          rw [h3] at h2
          have h4 := mul_le_mul_of_nonneg_left (hl1d x y) (div_nonneg (by linarith : (0:ℝ) ≤ 2 * b) h1b.le)
          rw [abs_sub_le_iff]
          constructor <;> nlinarith
        · intro ω hω
          refine ⟨convex_univ, fun m1 _ m2 _ a c ha hc hac => ?_⟩
          show optimalValue β P B (a • m1 + c • m2) ω ≤
            a • optimalValue β P B m1 ω + c • optimalValue β P B m2 ω
          simp only [smul_eq_mul]
          apply hOge
          intro π
          rw [hVaffm π ω hω m1 m2 a c hac]
          have := mul_le_mul_of_nonneg_left (hOle m1 ω hω π) ha
          have := mul_le_mul_of_nonneg_left (hOle m2 ω hω π) hc
          linarith
        · refine ⟨Real.toNNReal (1 / (1 - β)), fun ω hω => ?_⟩
          refine LipschitzWith.of_dist_le_mul fun m1 m2 => ?_
          rw [Real.coe_toNNReal _ (div_nonneg zero_le_one h1b.le), Real.dist_eq, Real.dist_eq]
          have key : ∀ m1 m2 : ℝ, optimalValue β P B m1 ω ≤
              optimalValue β P B m2 ω + 1 / (1 - β) * |m1 - m2| := by
            intro m1 m2
            apply hOge
            intro π
            have h1 := hVlipm π ω hω m1 m2
            have h2 := hOle m2 ω hω π
            have h5 := le_abs_self (subsidyValue β P B m1 π ω - subsidyValue β P B m2 π ω)
            rw [one_div_mul_eq_div]
            linarith
          have h1 := key m1 m2
          have h2 := key m2 m1
          rw [abs_sub_comm m2 m1] at h2
          rw [abs_sub_le_iff]
          constructor <;> linarith
