-- Prove2me | solution 1 for RelaxedIndexability.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:20:20.716797+00:00
-- url     : https://prove2.me/submissions/6b3ec111-ff96-4db0-8bf5-40e117f92467

import Mathlib
import Definitions.hex_15.hex_46.Def_RelaxedIndexability_Arm
import Definitions.hex_e7.hex_80.Def_RelaxedIndexability_Supplement_Indexable

open RelaxedIndexability
open RelaxedIndexability.Supplement

/-- **Theorem 2** (Liu, arXiv:2107.11939v4, Theorem 2, p.16; proof EC.4, pp.ec8–ec9): the restless
bandit is indexable (Definition 1) if `β ≤ 1/2`. For every number of arms, every arm and every
`0 < β ≤ 1/2`, the passive set increases monotonically from `∅` to the whole belief simplex.

**Formalization Note.** `β = 1/2` is included; `0 < β` is the standing assumption `β ∈ (0, 1)` of
p.6. -/
theorem solution (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) {N : ℕ}
    (arms : Fin N → RelaxedIndexability.Arm) :
    Indexable β arms := by
      intro n
      generalize arms n = A
      obtain ⟨K, P, B, hP⟩ := A
      rw [Matrix.mem_rowStochastic_iff_sum] at hP
      obtain ⟨hP0, hP1⟩ := hP
      have hβ1 : β < 1 := by linarith
      have h1β : 0 < 1 - β := by linarith
      -- simplex facts
      have hrow : ∀ k, P k ∈ stdSimplex ℝ (Fin K) := fun k => ⟨fun j => hP0 k j, hP1 k⟩
      have hmulP : ∀ x ∈ stdSimplex ℝ (Fin K), Matrix.vecMul x P ∈ stdSimplex ℝ (Fin K) := by
        intro x hx
        refine ⟨fun j => ?_, ?_⟩
        · simp only [Matrix.vecMul, dotProduct]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hx.1 i) (hP0 i j)
        · simp only [Matrix.vecMul, dotProduct]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hP1, mul_one]
          exact hx.2
      -- weighted average bounds
      have havg_le : ∀ x ∈ stdSimplex ℝ (Fin K), ∀ (f : Fin K → ℝ) (c : ℝ), (∀ k, f k ≤ c) →
          ∑ k, x k * f k ≤ c := by
        intro x hx f c hf
        calc ∑ k, x k * f k ≤ ∑ k, x k * c :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf k) (hx.1 k)
          _ = c := by rw [← Finset.sum_mul, hx.2, one_mul]
      have havg_ge : ∀ x ∈ stdSimplex ℝ (Fin K), ∀ (f : Fin K → ℝ) (c : ℝ), (∀ k, c ≤ f k) →
          c ≤ ∑ k, x k * f k := by
        intro x hx f c hf
        calc c = ∑ k, x k * c := by rw [← Finset.sum_mul, hx.2, one_mul]
          _ ≤ ∑ k, x k * f k :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf k) (hx.1 k)
      -- bounds on horizon values
      have hHb : ∀ (rA rP : (Fin K → ℝ) → ℝ) (a b : ℝ), a ≤ 0 → 0 ≤ b →
          (∀ x ∈ stdSimplex ℝ (Fin K), a ≤ rA x ∧ rA x ≤ b) →
          (∀ x ∈ stdSimplex ℝ (Fin K), a ≤ rP x ∧ rP x ≤ b) →
          ∀ n (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
            a / (1 - β) ≤ historyHorizonValue β P rA rP n π x ∧
            historyHorizonValue β P rA rP n π x ≤ b / (1 - β) := by
        intro rA rP a b ha hb hA hPs n
        induction n with
        | zero =>
          intro π x hx
          simp only [historyHorizonValue]
          exact ⟨div_nonpos_of_nonpos_of_nonneg ha h1β.le, div_nonneg hb h1β.le⟩
        | succ n ih =>
          intro π x hx
          have ea : a / (1 - β) = a + β * (a / (1 - β)) := by field_simp; ring
          have eb : b / (1 - β) = b + β * (b / (1 - β)) := by field_simp; ring
          simp only [historyHorizonValue]
          split_ifs
          · have l := havg_ge x hx _ _ fun k => (ih (fun h => π (some k :: h)) (P k) (hrow k)).1
            have u := havg_le x hx _ _ fun k => (ih (fun h => π (some k :: h)) (P k) (hrow k)).2
            constructor
            · rw [ea]; gcongr; exact (hA x hx).1
            · rw [eb]; gcongr; exact (hA x hx).2
          · have l := (ih (fun h => π (none :: h)) (Matrix.vecMul x P) (hmulP x hx)).1
            have u := (ih (fun h => π (none :: h)) (Matrix.vecMul x P) (hmulP x hx)).2
            constructor
            · rw [ea]; gcongr; exact (hPs x hx).1
            · rw [eb]; gcongr; exact (hPs x hx).2
      -- increments
      have hstep : ∀ {rA rP : (Fin K → ℝ) → ℝ} (n : ℕ) (π : Policy K) (x : Fin K → ℝ),
          historyHorizonValue β P rA rP (n + 1) π x = if π [] then
            rA x + β * ∑ k, x k * historyHorizonValue β P rA rP n (fun h => π (some k :: h)) (P k)
          else
            rP x + β * historyHorizonValue β P rA rP n (fun h => π (none :: h)) (Matrix.vecMul x P) :=
        fun _ _ _ => rfl
      have hHd : ∀ (rA rP : (Fin K → ℝ) → ℝ) (a b : ℝ), a ≤ 0 → 0 ≤ b →
          (∀ x ∈ stdSimplex ℝ (Fin K), a ≤ rA x ∧ rA x ≤ b) →
          (∀ x ∈ stdSimplex ℝ (Fin K), a ≤ rP x ∧ rP x ≤ b) →
          ∀ n (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
            |historyHorizonValue β P rA rP (n + 1) π x - historyHorizonValue β P rA rP n π x|
              ≤ (b - a) * β ^ n := by
        intro rA rP a b ha hb hA hPs n
        induction n with
        | zero =>
          intro π x hx
          simp only [historyHorizonValue]
          split_ifs
          · simp only [mul_zero, Finset.sum_const_zero, add_zero, sub_zero, pow_zero, mul_one]
            rw [abs_le]; constructor <;> linarith [hA x hx]
          · simp only [mul_zero, add_zero, sub_zero, pow_zero, mul_one]
            rw [abs_le]; constructor <;> linarith [hPs x hx]
        | succ n ih =>
          intro π x hx
          rw [hstep (n + 1) π x, hstep n π x]
          split_ifs
          · have e : rA x + β * ∑ k, x k * historyHorizonValue β P rA rP (n + 1)
                (fun h => π (some k :: h)) (P k) -
                (rA x + β * ∑ k, x k * historyHorizonValue β P rA rP n (fun h => π (some k :: h)) (P k))
                = β * ∑ k, x k * (historyHorizonValue β P rA rP (n + 1)
                (fun h => π (some k :: h)) (P k) - historyHorizonValue β P rA rP n
                (fun h => π (some k :: h)) (P k)) := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; ring
            rw [e, abs_mul, abs_of_pos hβ0, pow_succ]
            have : |∑ k, x k * (historyHorizonValue β P rA rP (n + 1)
                (fun h => π (some k :: h)) (P k) - historyHorizonValue β P rA rP n
                (fun h => π (some k :: h)) (P k))| ≤ (b - a) * β ^ n := by
              rw [abs_le]; constructor
              · apply havg_ge x hx; intro k
                have := ih (fun h => π (some k :: h)) (P k) (hrow k); rw [abs_le] at this; linarith
              · apply havg_le x hx; intro k
                have := ih (fun h => π (some k :: h)) (P k) (hrow k); rw [abs_le] at this; linarith
            calc β * _ ≤ β * ((b - a) * β ^ n) := by gcongr
              _ = _ := by ring
          · have e : rP x + β * historyHorizonValue β P rA rP (n + 1) (fun h => π (none :: h)) (Matrix.vecMul x P)
                - (rP x + β * historyHorizonValue β P rA rP n (fun h => π (none :: h)) (Matrix.vecMul x P))
                = β * (historyHorizonValue β P rA rP (n + 1) (fun h => π (none :: h)) (Matrix.vecMul x P)
                  - historyHorizonValue β P rA rP n (fun h => π (none :: h)) (Matrix.vecMul x P)) := by ring
            rw [e, abs_mul, abs_of_pos hβ0, pow_succ]
            have := ih (fun h => π (none :: h)) (Matrix.vecMul x P) (hmulP x hx)
            calc β * _ ≤ β * ((b - a) * β ^ n) := by gcongr
              _ = _ := by ring
      -- convergence + bounds on values
      have hV : ∀ (rA rP : (Fin K → ℝ) → ℝ) (a b : ℝ), a ≤ 0 → 0 ≤ b →
          (∀ x ∈ stdSimplex ℝ (Fin K), a ≤ rA x ∧ rA x ≤ b) →
          (∀ x ∈ stdSimplex ℝ (Fin K), a ≤ rP x ∧ rP x ≤ b) →
          ∀ (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
            Filter.Tendsto (fun n => historyHorizonValue β P rA rP n π x) Filter.atTop
              (nhds (historyValue β P rA rP π x)) ∧
            a / (1 - β) ≤ historyValue β P rA rP π x ∧
            historyValue β P rA rP π x ≤ b / (1 - β) := by
        intro rA rP a b ha hb hA hPs π x hx
        have hc : CauchySeq (fun n => historyHorizonValue β P rA rP n π x) := by
          apply cauchySeq_of_le_geometric β (b - a) hβ1
          intro n
          rw [Real.dist_eq, abs_sub_comm]
          exact hHd rA rP a b ha hb hA hPs n π x hx
        obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
        have hT : Filter.Tendsto (fun n => historyHorizonValue β P rA rP n π x) Filter.atTop
            (nhds (historyValue β P rA rP π x)) := by
          rw [historyValue, hL.limUnder_eq]; exact hL
        refine ⟨hT, ?_, ?_⟩
        · exact ge_of_tendsto' hT fun n => (hHb rA rP a b ha hb hA hPs n π x hx).1
        · exact le_of_tendsto' hT fun n => (hHb rA rP a b ha hb hA hPs n π x hx).2
      -- reward bound
      set CB : ℝ := ∑ i, |B i| with hCB
      have hCB0 : 0 ≤ CB := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hBb : ∀ x ∈ stdSimplex ℝ (Fin K), -CB ≤ dotProduct x B ∧ dotProduct x B ≤ CB := by
        intro x hx
        have hx1 : ∀ i, x i ≤ 1 := fun i => by
          rw [← hx.2]; exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
        have : |dotProduct x B| ≤ CB := by
          calc |dotProduct x B| ≤ ∑ i, |x i * B i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, |B i| := Finset.sum_le_sum fun i _ => by
                rw [abs_mul, abs_of_nonneg (hx.1 i)]
                exact mul_le_of_le_one_left (abs_nonneg _) (hx1 i)
        exact abs_le.mp this
      -- shift lemma
      have hshiftH : ∀ (m m' : ℝ) n (π : Policy K) (x : Fin K → ℝ),
          historyHorizonValue β P (fun y => dotProduct y B) (fun _ => m') n π x =
            historyHorizonValue β P (fun y => dotProduct y B) (fun _ => m) n π x +
            (m' - m) * historyHorizonValue β P (fun _ => 0) (fun _ => 1) n π x := by
        intro m m' n
        induction n with
        | zero => intro π x; simp [historyHorizonValue]
        | succ n ih =>
          intro π x
          rw [hstep n π x, hstep n π x, hstep n π x]
          split_ifs
          · simp only [ih]
            rw [show ∀ (f g : Fin K → ℝ), ∑ k, x k * (f k + (m' - m) * g k) =
                ∑ k, x k * f k + (m' - m) * ∑ k, x k * g k from fun f g => by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun k _ => by ring]
            ring
          · rw [ih]; ring
      -- passive time
      have hT : ∀ (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
          Filter.Tendsto (fun n => historyHorizonValue β P (fun _ => 0) (fun _ => 1) n π x)
            Filter.atTop (nhds (policyPassiveTime β P π x)) ∧
          0 ≤ policyPassiveTime β P π x ∧ policyPassiveTime β P π x ≤ 1 / (1 - β) := by
        intro π x hx
        have := hV (fun _ => 0) (fun _ => 1) 0 1 le_rfl zero_le_one
          (fun _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => ⟨zero_le_one, le_rfl⟩) π x hx
        rw [zero_div] at this
        exact this
      have hSV : ∀ (m : ℝ) (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
          Filter.Tendsto (fun n => historyHorizonValue β P (fun y => dotProduct y B) (fun _ => m) n π x)
            Filter.atTop (nhds (subsidyValue β P B m π x)) ∧
          -(CB + |m|) / (1 - β) ≤ subsidyValue β P B m π x ∧
          subsidyValue β P B m π x ≤ (CB + |m|) / (1 - β) := by
        intro m π x hx
        have := hV (fun y => dotProduct y B) (fun _ => m) (-(CB + |m|)) (CB + |m|)
          (by linarith [abs_nonneg m]) (by linarith [abs_nonneg m])
          (fun y hy => ⟨by linarith [hBb y hy, abs_nonneg m], by linarith [hBb y hy, abs_nonneg m]⟩)
          (fun y hy => ⟨by linarith [neg_abs_le m], by linarith [le_abs_self m]⟩) π x hx
        exact this
      have hshiftV : ∀ (m m' : ℝ) (π : Policy K), ∀ x ∈ stdSimplex ℝ (Fin K),
          subsidyValue β P B m' π x = subsidyValue β P B m π x + (m' - m) * policyPassiveTime β P π x := by
        intro m m' π x hx
        have h1 := (hSV m' π x hx).1
        have h2 := ((hSV m π x hx).1).add (((hT π x hx).1).const_mul (m' - m))
        simp_rw [← hshiftH m m'] at h2
        exact tendsto_nhds_unique h1 h2
      have hbdd : ∀ (m : ℝ), ∀ x ∈ stdSimplex ℝ (Fin K),
          BddAbove (Set.range fun π : Policy K => subsidyValue β P B m π x) := by
        intro m x hx
        refine ⟨(CB + |m|) / (1 - β), ?_⟩
        rintro _ ⟨π, rfl⟩
        exact (hSV m π x hx).2.2
      have hVmono : ∀ (m m' : ℝ), m ≤ m' → ∀ x ∈ stdSimplex ℝ (Fin K),
          optimalValue β P B m x ≤ optimalValue β P B m' x ∧
          optimalValue β P B m' x ≤ optimalValue β P B m x + (m' - m) / (1 - β) := by
        intro m m' hm x hx
        constructor
        · apply ciSup_le; intro π
          refine le_trans ?_ (le_ciSup (hbdd m' x hx) π)
          rw [hshiftV m m' π x hx]
          have := (hT π x hx).2.1
          nlinarith
        · apply ciSup_le; intro π
          rw [hshiftV m m' π x hx]
          have h1 := le_ciSup (hbdd m x hx) π
          have h2 := (hT π x hx).2.2
          have h3 : (m' - m) * policyPassiveTime β P π x ≤ (m' - m) / (1 - β) := by
            calc (m' - m) * policyPassiveTime β P π x ≤ (m' - m) * (1 / (1 - β)) :=
                  mul_le_mul_of_nonneg_left h2 (by linarith)
              _ = _ := by ring
          simp only [optimalValue] at h1 ⊢
          linarith
      -- upper bound of optimal value
      have hVup : ∀ (m b : ℝ), 0 ≤ b → m ≤ b → CB ≤ b → ∀ x ∈ stdSimplex ℝ (Fin K),
          optimalValue β P B m x ≤ b / (1 - β) := by
        intro m b hb hmb hCBb x hx
        apply ciSup_le; intro π
        exact (hV (fun y => dotProduct y B) (fun _ => m) (-(CB + |m|)) b
          (by linarith [abs_nonneg m]) hb
          (fun y hy => ⟨by linarith [hBb y hy, abs_nonneg m], by linarith [hBb y hy]⟩)
          (fun y hy => ⟨by linarith [neg_abs_le m], hmb⟩) π x hx).2.2
      -- always active policy
      have hact : ∀ (m : ℝ), ∀ x ∈ stdSimplex ℝ (Fin K), -CB / (1 - β) ≤ optimalValue β P B m x := by
        intro m x hx
        have heq : ∀ n (y : Fin K → ℝ),
            historyHorizonValue β P (fun y => dotProduct y B) (fun _ => m) n (fun _ => true) y =
            historyHorizonValue β P (fun y => dotProduct y B) (fun _ => 0) n (fun _ => true) y := by
          intro n
          induction n with
          | zero => intro y; rfl
          | succ n ih =>
            intro y
            rw [hstep n _ y, hstep n _ y]
            simp only [if_true]
            simp_rw [ih]
        have h0 := hV (fun y => dotProduct y B) (fun _ => 0) (-CB) CB (by linarith) hCB0
          (fun y hy => hBb y hy) (fun y hy => ⟨by linarith, hCB0⟩) (fun _ => true) x hx
        have h1 := (hSV m (fun _ => true) x hx).1
        simp_rw [heq] at h1
        have he := tendsto_nhds_unique h1 h0.1
        refine le_trans ?_ (le_ciSup (hbdd m x hx) (fun _ => true))
        show _ ≤ subsidyValue β P B m (fun _ => true) x
        rw [he]; exact h0.2.1
      -- always passive policy
      have hpas : ∀ (m : ℝ), ∀ x ∈ stdSimplex ℝ (Fin K), m / (1 - β) ≤ optimalValue β P B m x := by
        intro m x hx
        have heq : ∀ n (y : Fin K → ℝ),
            historyHorizonValue β P (fun y => dotProduct y B) (fun _ => m) n (fun _ => false) y =
            m * (1 - β ^ n) / (1 - β) := by
          intro n
          induction n with
          | zero => intro y; simp [historyHorizonValue]
          | succ n ih =>
            intro y
            rw [hstep n _ y]
            simp only [Bool.false_eq_true, if_false]
            rw [ih]
            field_simp
            ring
        have h1 := (hSV m (fun _ => false) x hx).1
        simp_rw [heq] at h1
        have h2 : Filter.Tendsto (fun n : ℕ => m * (1 - β ^ n) / (1 - β)) Filter.atTop
            (nhds (m * (1 - 0) / (1 - β))) :=
          ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)).const_mul m).div_const _
        rw [sub_zero, mul_one] at h2
        have he := tendsto_nhds_unique h1 h2
        refine le_trans ?_ (le_ciSup (hbdd m x hx) (fun _ => false))
        show _ ≤ subsidyValue β P B m (fun _ => false) x
        rw [he]
      have hact1 : ∀ (m : ℝ) (ω : Fin K → ℝ), optimalActionValue β P B m true ω =
          dotProduct ω B + β * ∑ k, ω k * optimalValue β P B m (P k) := fun _ _ => rfl
      have hact0 : ∀ (m : ℝ) (ω : Fin K → ℝ), optimalActionValue β P B m false ω =
          m + β * optimalValue β P B m (Matrix.vecMul ω P) := fun _ _ => rfl
      refine ⟨?_, ?_, ?_⟩
      · intro m m' hmm' ω hω
        obtain ⟨hS, h⟩ := hω
        refine ⟨hS, ?_⟩
        rw [hact1, hact0] at h ⊢
        have hsum : ∑ k, ω k * optimalValue β P B m' (P k) - ∑ k, ω k * optimalValue β P B m (P k)
            ≤ (m' - m) / (1 - β) := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [← mul_sub]
          apply havg_le ω hS
          intro k
          have := (hVmono m m' hmm' (P k) (hrow k)).2
          linarith
        have hP' := (hVmono m m' hmm' (Matrix.vecMul ω P) (hmulP ω hS)).1
        have hc : β * ((m' - m) / (1 - β)) ≤ m' - m := by
          rw [mul_div_assoc', div_le_iff₀ h1β]; nlinarith
        have e1 := mul_le_mul_of_nonneg_left hsum hβ0.le
        have e2 := mul_le_mul_of_nonneg_left hP' hβ0.le
        rw [mul_sub] at e1
        linarith
      · ext ω
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
        intro h
        have hS := (h 0).1
        set M := CB / (1 - β) with hM
        have hM0 : 0 ≤ M := div_nonneg hCB0 h1β.le
        have hCBM : CB ≤ M := by rw [hM, le_div_iff₀ h1β]; nlinarith
        have hβM : β * M ≤ M := by nlinarith
        obtain ⟨_, h2⟩ := h (-3 * M - 1)
        rw [hact1, hact0] at h2
        have u := hVup (-3 * M - 1) CB hCB0 (by linarith) le_rfl (Matrix.vecMul ω P) (hmulP ω hS)
        have l : -M ≤ ∑ k, ω k * optimalValue β P B (-3 * M - 1) (P k) := by
          apply havg_ge ω hS; intro k
          have := hact (-3 * M - 1) (P k) (hrow k)
          rw [neg_div] at this; exact this
        have e1 := mul_le_mul_of_nonneg_left u hβ0.le
        have e2 := mul_le_mul_of_nonneg_left l hβ0.le
        have := (hBb ω hS).1
        rw [← hM] at e1
        linarith
      · ext ω
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨m, hS, _⟩; exact hS
        · intro hS
          refine ⟨CB, hS, ?_⟩
          rw [hact1, hact0]
          have u : ∑ k, ω k * optimalValue β P B CB (P k) ≤ CB / (1 - β) := by
            apply havg_le ω hS; intro k
            exact hVup CB CB hCB0 le_rfl le_rfl (P k) (hrow k)
          have l := hpas CB (Matrix.vecMul ω P) (hmulP ω hS)
          have e1 := mul_le_mul_of_nonneg_left u hβ0.le
          have e2 := mul_le_mul_of_nonneg_left l hβ0.le
          have := (hBb ω hS).2
          linarith
