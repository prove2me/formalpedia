-- Prove2me | solution 1 for QuantileMDP.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:17:24.422741+00:00
-- url     : https://prove2.me/submissions/2d070729-ae9d-4bae-99f2-a83a43d124fc

import Mathlib
import Definitions.hex_d6.hex_78.Def_QuantileMDP_quantile
import Definitions.hex_7f.hex_30.Def_QuantileMDP_Model
import Definitions.hex_3b.hex_ad.Def_QuantileMDP_opt
import Definitions.hex_48.hex_59.Def_QuantileMDP_dpValue
import Definitions.hex_63.hex_5a.Def_QuantileMDP_optValue
import Definitions.hex_cf.hex_07.Def_QuantileMDP_augmentedPolicy

namespace QuantileMDP.Supplement

/-- Theorem 3 (Optimal Policy), corrected budget. Augment the state with a quantile level: start
at `τ_0 = τ`, play `μ_t(S_t, τ_t) = act t S_t τ_t`, an `argmax_a ṽ_t(S_t, τ_t, a)` over the
admissible actions, and after reaching `S_{t+1} = s_i` set `τ_{t+1} = q*_i`, where
`q* = next t S_t τ_t` is a solution of `OPT(S_t, μ_t(S_t, τ_t), τ_t, v_{t+1}(·,·))` with `v_{t+1}`
computed as in Theorem 2. For **every** such choice of maximizing actions and of OPT solutions,
the resulting policy is admissible, optimal for the objective (3), and obtains `v_0(s_0, τ_0)`.
Li, Zhong, Brandeau, *Quantile Markov Decision Processes*, arXiv:1711.05788v5, §3.3, Theorem 3,
pp.13–14.

**Formalization Note** `ṽ_t(s, τ, a)` is `optValueAct M T t s τ a` (§3.2), `v_{t+1}` is
`dpValue M T (t + 1)` (the recursion of Theorem 2), and `OPT(s, τ, a, w)` is `opt` with
`p_i = P_t(s_i | s, a)`, `g_i(q) = w(s_i, q) + r_t(s, a, s_i)` and the corrected budget
`∑ p_i q_i < τ ∨ ∑ p_i q_i = 0` (the printed `≤ τ` makes the statement false). "`q*` is the
solution" is: `q*` is feasible and its objective equals the optimal value `opt`. The maximizing
and solution properties are required for `t < T` and `τ ∈ [0,1]`, where the page uses them; the
action map is required admissible everywhere so that the induced history-dependent policy
(`augmentedPolicy act next 0 τ₀`) is admissible at every time. Every horizon `T` (including `0`)
and every `τ₀ ∈ [0,1]`. -/
theorem theorem_3_p2o_stage3 {S A : Type*} [Fintype S] [Fintype A] (M : Model S A) (T : ℕ)
    (act : ℕ → S → ℝ → A) (next : ℕ → S → ℝ → S → ℝ)
    (hadm : ∀ t s τ, act t s τ ∈ M.adm t s)
    (hmax : ∀ t < T, ∀ s τ, τ ∈ Set.Icc (0 : ℝ) 1 → ∀ a ∈ M.adm t s,
      optValueAct M T t s τ a ≤ optValueAct M T t s τ (act t s τ))
    (hsol : ∀ t < T, ∀ s τ, τ ∈ Set.Icc (0 : ℝ) 1 →
      next t s τ ∈ Feasible (fun i => (M.P t s (act t s τ) i).toReal) τ ∧
        (⨅ i, ⨅ (_ : next t s τ i ≠ 1),
            (dpValue M T (t + 1) i (next t s τ i) + ((M.r t s (act t s τ) i : ℝ) : EReal))) =
          opt (fun i => (M.P t s (act t s τ) i).toReal)
            (fun i q => dpValue M T (t + 1) i q + ((M.r t s (act t s τ) i : ℝ) : EReal)) τ)
    (s₀ : S) (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Icc (0 : ℝ) 1) :
    M.Admissible (augmentedPolicy act next 0 τ₀) ∧
      (∀ π : Policy S A, M.Admissible π →
        quantile (rewardLaw M T π s₀) τ₀ ≤
          quantile (rewardLaw M T (augmentedPolicy act next 0 τ₀) s₀) τ₀) ∧
      quantile (rewardLaw M T (augmentedPolicy act next 0 τ₀) s₀) τ₀ = dpValue M T 0 s₀ τ₀ := by
        classical
        -- EReal criterion
        have hcrit : ∀ a b : EReal, (∀ y : ℝ, (y:EReal) < a → (y:EReal) ≤ b) → a ≤ b := by
          intro a b h
          by_contra hab
          rw [not_le] at hab
          obtain ⟨c, hbc, hca⟩ := exists_between hab
          have hc1 : c ≠ ⊤ := ne_top_of_lt hca
          have hc2 : c ≠ ⊥ := ne_bot_of_gt hbc
          have := h c.toReal (by rwa [EReal.coe_toReal hc1 hc2])
          rw [EReal.coe_toReal hc1 hc2] at this
          exact absurd this (not_le.mpr hbc)
        have hshlt : ∀ (z : EReal) (y r : ℝ), (y:EReal) < z + (r:EReal) → ((y - r : ℝ) : EReal) < z := by
          intro z y r h
          induction z using EReal.rec with
          | bot => simp at h
          | top => exact EReal.coe_lt_top _
          | coe x =>
            rw [← EReal.coe_add] at h
            exact_mod_cast (by have := (EReal.coe_lt_coe_iff.mp h); linarith : y - r < x)
        have hshle : ∀ (z : EReal) (y r : ℝ), ((y - r : ℝ) : EReal) ≤ z → (y:EReal) ≤ z + (r:EReal) := by
          intro z y r h
          induction z using EReal.rec with
          | bot => rw [le_bot_iff] at h; exact absurd h (EReal.coe_ne_bot _)
          | top => simp
          | coe x =>
            rw [← EReal.coe_add]
            exact_mod_cast (by have := (EReal.coe_le_coe_iff.mp h); linarith : y ≤ x + r)
        -- quantile facts
        have Q1 : ∀ (μ : MeasureTheory.Measure ℝ), MeasureTheory.IsProbabilityMeasure μ → ∀ τ : ℝ, τ ≠ 0 → τ ≤ 1 → ∀ y : ℝ,
            (y : EReal) < quantile μ τ → μ (Set.Iic y) < ENNReal.ofReal τ := by
          intro μ hμ τ hτ0 hτ1 y h
          unfold quantile at h
          rw [if_neg hτ0] at h
          by_cases h1 : τ = 1
          · rw [if_pos h1] at h
            subst h1
            by_contra hc
            rw [not_lt, ENNReal.ofReal_one] at hc
            have h2 : μ (Set.Iic y) = 1 := le_antisymm MeasureTheory.prob_le_one hc
            have : sInf ((fun x : ℝ => (x : EReal)) '' {U : ℝ | μ (Set.Iic U) = 1}) ≤ y :=
              sInf_le ⟨y, h2, rfl⟩
            exact absurd h (not_lt.mpr this)
          · rw [if_neg h1] at h
            by_contra hc
            rw [not_lt] at hc
            have : sInf ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ENNReal.ofReal τ ≤ μ (Set.Iic x)}) ≤ y :=
              sInf_le ⟨y, hc, rfl⟩
            exact absurd h (not_lt.mpr this)
        have Q2 : ∀ (μ : MeasureTheory.Measure ℝ), MeasureTheory.IsProbabilityMeasure μ → ∀ τ : ℝ, τ ≠ 0 → τ ≤ 1 → ∀ y : ℝ,
            μ (Set.Iic y) < ENNReal.ofReal τ → (y : EReal) ≤ quantile μ τ := by
          intro μ hμ τ hτ0 hτ1 y h
          unfold quantile
          rw [if_neg hτ0]
          by_cases h1 : τ = 1
          · rw [if_pos h1]
            subst h1
            apply le_sInf
            rintro _ ⟨x, hx, rfl⟩
            have hx' : μ (Set.Iic x) = 1 := hx
            by_contra hxy
            rw [not_le, EReal.coe_lt_coe_iff] at hxy
            have := MeasureTheory.measure_mono (μ := μ) (Set.Iic_subset_Iic.mpr hxy.le)
            rw [hx', ENNReal.ofReal_one] at *
            exact absurd (lt_of_le_of_lt this h) (lt_irrefl _)
          · rw [if_neg h1]
            apply le_sInf
            rintro _ ⟨x, hx, rfl⟩
            have hx' : ENNReal.ofReal τ ≤ μ (Set.Iic x) := hx
            by_contra hxy
            rw [not_le, EReal.coe_lt_coe_iff] at hxy
            have := MeasureTheory.measure_mono (μ := μ) (Set.Iic_subset_Iic.mpr hxy.le)
            exact absurd (lt_of_le_of_lt (hx'.trans this) h) (lt_irrefl _)
        have Q3 : ∀ (μ : MeasureTheory.Measure ℝ), MeasureTheory.IsProbabilityMeasure μ → ∀ y : ℝ,
            (y : EReal) < quantile μ 0 → ∃ D : ℝ, y < D ∧ μ (Set.Iio D) = 0 := by
          intro μ hμ y h
          unfold quantile at h
          rw [if_pos rfl] at h
          obtain ⟨_, ⟨D, hD, rfl⟩, hlt⟩ := lt_sSup_iff.mp h
          refine ⟨D, EReal.coe_lt_coe_iff.mp hlt, ?_⟩
          rw [← Set.compl_Ici, MeasureTheory.prob_compl_eq_zero_iff measurableSet_Ici]
          exact hD
        have Q4 : ∀ (μ : MeasureTheory.Measure ℝ), MeasureTheory.IsProbabilityMeasure μ → ∀ y : ℝ,
            μ (Set.Iio y) = 0 → (y : EReal) ≤ quantile μ 0 := by
          intro μ hμ y h
          unfold quantile
          rw [if_pos rfl]
          apply le_sSup
          refine ⟨y, ?_, rfl⟩
          show μ (Set.Ici y) = 1
          rw [← MeasureTheory.prob_compl_eq_zero_iff measurableSet_Ici, Set.compl_Ici]
          exact h
        have hMix : ∀ (μ : MeasureTheory.Measure ℝ) (ν : S → MeasureTheory.Measure ℝ) (p : PMF S) (r : S → ℝ),
            MeasureTheory.IsProbabilityMeasure μ → (∀ i, MeasureTheory.IsProbabilityMeasure (ν i)) →
            (∀ B : Set ℝ, MeasurableSet B → μ B = ∑ i, p i * ν i ((fun x => x + r i) ⁻¹' B)) →
            ∀ τ ∈ Set.Icc (0:ℝ) 1, quantile μ τ =
              opt (fun i => (p i).toReal) (fun i q => quantile (ν i) q + ((r i : ℝ) : EReal)) τ := by
          intro μ ν p r hμ hν hdec τ hτ
          have hpre_Iic : ∀ i y, (fun x => x + r i) ⁻¹' Set.Iic y = Set.Iic (y - r i) := by
            intro i y; ext x; simp [le_sub_iff_add_le]
          have hpre_Iio : ∀ i y, (fun x => x + r i) ⁻¹' Set.Iio y = Set.Iio (y - r i) := by
            intro i y; ext x; simp [lt_sub_iff_add_lt]
          have hdIic : ∀ y, μ (Set.Iic y) = ∑ i, p i * ν i (Set.Iic (y - r i)) := by
            intro y; rw [hdec _ measurableSet_Iic]; simp only [hpre_Iic]
          have hdIio : ∀ y, μ (Set.Iio y) = ∑ i, p i * ν i (Set.Iio (y - r i)) := by
            intro y; rw [hdec _ measurableSet_Iio]; simp only [hpre_Iio]
          have hpsum : ∑ i, (p i).toReal = 1 := by
            have h1 := PMF.tsum_coe p
            rw [tsum_fintype] at h1
            rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top p i), h1]
            simp
          apply le_antisymm
          · -- (B)
            apply hcrit; intro y hy
            by_cases hτ0 : τ = 0
            · subst hτ0
              obtain ⟨D, hyD, hD⟩ := Q3 μ hμ y hy
              rw [hdIio, Finset.sum_eq_zero_iff] at hD
              let q : S → ℝ := fun i => if p i = 0 then 1 else 0
              have hqF : q ∈ Feasible (fun i => (p i).toReal) 0 := by
                refine ⟨fun i => ?_, Or.inr ?_⟩
                · simp only [q]; split_ifs <;> simp
                · apply Finset.sum_eq_zero; intro i _; simp only [q]; split_ifs with h
                  · simp [h]
                  · simp
              unfold opt
              refine le_iSup₂_of_le q hqF ?_
              apply le_iInf; intro i; apply le_iInf; intro hqi
              have hpi : p i ≠ 0 := by intro h; apply hqi; simp [q, h]
              have hqi0 : q i = 0 := by simp [q, hpi]
              rw [hqi0]
              apply hshle
              have h1 := (mul_eq_zero.mp (hD i (Finset.mem_univ _))).resolve_left hpi
              have h2 := Q4 (ν i) (hν i) (D - r i) h1
              exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) h2
            · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
              have h1 := Q1 μ hμ τ hτ0 hτ.2 y hy
              set F : S → ℝ := fun i => (ν i (Set.Iic (y - r i))).toReal with hF
              have hm : (μ (Set.Iic y)).toReal = ∑ i, (p i).toReal * F i := by
                rw [hdIic, ENNReal.toReal_sum]
                · simp [F, ENNReal.toReal_mul]
                · intro i _; exact ENNReal.mul_ne_top (PMF.apply_ne_top p i) (MeasureTheory.measure_ne_top _ _)
              have hmlt : (μ (Set.Iic y)).toReal < τ := by
                have := (ENNReal.toReal_lt_toReal (MeasureTheory.measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h1
                rwa [ENNReal.toReal_ofReal hτ.1] at this
              set ε := (τ - (μ (Set.Iic y)).toReal) / 2 with hε
              have hεpos : 0 < ε := by rw [hε]; linarith
              let q : S → ℝ := fun i => min 1 (F i + ε)
              have hF0 : ∀ i, 0 ≤ F i := fun i => ENNReal.toReal_nonneg
              have hqF : q ∈ Feasible (fun i => (p i).toReal) τ := by
                refine ⟨fun i => ⟨le_min zero_le_one (by linarith [hF0 i]), min_le_left _ _⟩, Or.inl ?_⟩
                calc ∑ i, (p i).toReal * q i ≤ ∑ i, (p i).toReal * (F i + ε) := by
                      apply Finset.sum_le_sum; intro i _
                      exact mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg
                  _ = (μ (Set.Iic y)).toReal + ε := by
                      rw [hm]
                      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul]
                  _ < τ := by rw [hε]; linarith
              unfold opt
              refine le_iSup₂_of_le q hqF ?_
              apply le_iInf; intro i; apply le_iInf; intro hqi
              have hqi' : q i = F i + ε := by
                rcases min_choice 1 (F i + ε) with h | h
                · exact absurd h hqi
                · exact h
              apply hshle
              apply Q2 (ν i) (hν i) (q i) (by rw [hqi']; linarith [hF0 i]) (min_le_left _ _)
              rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top (ν i) (Set.Iic (y - r i)))]
              rw [ENNReal.ofReal_lt_ofReal_iff (by rw [hqi']; linarith [hF0 i])]
              rw [hqi']; show F i < F i + ε; linarith
          · -- (A)
            unfold opt
            apply iSup₂_le; intro q hq
            apply hcrit; intro y hy
            have hall : ∀ i, ν i (Set.Iic (y - r i)) ≤ ENNReal.ofReal (q i) := by
              intro i
              by_cases hqi1 : q i = 1
              · rw [hqi1, ENNReal.ofReal_one]; exact MeasureTheory.prob_le_one
              · have hlt : (y : EReal) < quantile (ν i) (q i) + ((r i : ℝ) : EReal) :=
                  lt_of_lt_of_le hy (le_trans (iInf_le _ i) (iInf_le _ hqi1))
                have hlt' := hshlt _ _ _ hlt
                by_cases hqi0 : q i = 0
                · rw [hqi0] at hlt'
                  obtain ⟨D, hD1, hD2⟩ := Q3 (ν i) (hν i) _ hlt'
                  rw [MeasureTheory.measure_mono_null (Set.Iic_subset_Iio.mpr hD1) hD2]; exact bot_le
                · exact (Q1 (ν i) (hν i) (q i) hqi0 (hq.1 i).2 _ hlt').le
            have hle : μ (Set.Iic y) ≤ ENNReal.ofReal (∑ i, (p i).toReal * q i) := by
              rw [hdIic, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg (hq.1 i).1)]
              apply Finset.sum_le_sum; intro i _
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top p i)]
              exact mul_le_mul' le_rfl (hall i)
            by_cases hτ0 : τ = 0
            · subst hτ0
              have hs0 : ∑ i, (p i).toReal * q i = 0 := by
                rcases hq.2 with h | h
                · have : 0 ≤ ∑ i, (p i).toReal * q i :=
                    Finset.sum_nonneg (fun i _ => mul_nonneg ENNReal.toReal_nonneg (hq.1 i).1)
                  linarith
                · exact h
              rw [hs0, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
              exact Q4 μ hμ y (MeasureTheory.measure_mono_null Set.Iio_subset_Iic_self hle)
            · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
              apply Q2 μ hμ τ hτ0 hτ.2 y
              refine lt_of_le_of_lt hle ?_
              rw [ENNReal.ofReal_lt_ofReal_iff hτpos]
              rcases hq.2 with h | h
              · exact h
              · rw [h]; exact hτpos
        have hEval : ∀ (M' : Model S A) (n : ℕ) (π : Policy S A) (s : S) (B : Set ℝ),
            rewardLaw M' n π s B = ∑ g : Fin n → S, pathWeight M' π (Fin.cons s g : Fin (n+1) → S) *
              B.indicator 1 (pathReward M' π (Fin.cons s g : Fin (n+1) → S)) := by
          intro M' n π s B
          simp [rewardLaw, MeasureTheory.Measure.dirac_apply]
        have hPP : ∀ (n : ℕ) (s : S) (h : Fin (n+1) → S) (t : Fin n),
            pathPrefix (Fin.cons s h : Fin (n+2) → S) t.succ = Fin.cons s (pathPrefix h t) := by
          intro n s h t
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [pathPrefix]
          · intro j
            have : (Fin.castLE (by have := t.succ.isLt; omega) j.succ : Fin (n+2)) =
                (Fin.castLE (by have := t.isLt; omega) j : Fin (n+1)).succ := Fin.ext (by simp)
            simp only [pathPrefix, this, Fin.cons_succ]
        have hPP0 : ∀ (n : ℕ) (s : S) (h : Fin (n+1) → S),
            pathPrefix (Fin.cons s h : Fin (n+2) → S) (0 : Fin (n+1)) = fun _ => s := by
          intro n s h
          funext j
          have : (Fin.castLE (by omega) j : Fin (n+2)) = 0 := Fin.ext (by rw [Fin.val_castLE]; have := j.isLt; simp only [Fin.val_zero] at this ⊢; omega)
          simp only [pathPrefix, this, Fin.cons_zero]
        have hπ0 : ∀ (π : Policy S A) (s : S) (k : ℕ) (f : Fin (k+1) → S), k = 0 → (∀ j, f j = s) →
            π k f = π 0 (fun _ => s) := by
          intro π s k f hk hf; subst hk; congr; funext j; exact hf j
        have hW : ∀ (M' : Model S A) (n : ℕ) (π : Policy S A) (s i : S) (g : Fin n → S),
            pathWeight M' π (Fin.cons s (Fin.cons i g) : Fin (n+2) → S) =
              M'.P 0 s (π 0 (fun _ => s)) i * pathWeight (M'.shift 1) (π.tail s) (Fin.cons i g : Fin (n+1) → S) := by
          intro M' n π s i g
          unfold pathWeight
          rw [Fin.prod_univ_succ]
          congr 1
          · rw [hπ0 π s _ _ (by simp) (fun j => congrFun (hPP0 n s (Fin.cons i g)) j)]
            simp
          · apply Finset.prod_congr rfl
            intro t _
            rw [hPP]
            simp only [Model.shift, Policy.tail]
            rw [Nat.add_comm 1]
            simp
        have hR : ∀ (M' : Model S A) (n : ℕ) (π : Policy S A) (s i : S) (g : Fin n → S),
            pathReward M' π (Fin.cons s (Fin.cons i g) : Fin (n+2) → S) =
              M'.r 0 s (π 0 (fun _ => s)) i + pathReward (M'.shift 1) (π.tail s) (Fin.cons i g : Fin (n+1) → S) := by
          intro M' n π s i g
          unfold pathReward
          rw [Fin.sum_univ_succ]
          congr 1
          · rw [hπ0 π s _ _ (by simp) (fun j => congrFun (hPP0 n s (Fin.cons i g)) j)]
            simp
          · apply Finset.sum_congr rfl
            intro t _
            rw [hPP]
            simp only [Model.shift, Policy.tail]
            rw [Nat.add_comm 1]
            simp
        have Dec : ∀ (M' : Model S A) (n : ℕ) (π : Policy S A) (s : S) (B : Set ℝ),
            rewardLaw M' (n+1) π s B = ∑ i, M'.P 0 s (π 0 (fun _ => s)) i *
              rewardLaw (M'.shift 1) n (π.tail s) i ((fun x => x + M'.r 0 s (π 0 (fun _ => s)) i) ⁻¹' B) := by
          intro M' n π s B
          rw [hEval]
          simp only [hEval, Finset.mul_sum]
          rw [← (Fin.consEquiv (fun _ => S)).sum_comp, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro g _
          show pathWeight M' π (Fin.cons s (Fin.cons i g)) * B.indicator 1 (pathReward M' π (Fin.cons s (Fin.cons i g))) = _
          rw [hW, hR, mul_assoc]
          congr 1
          congr 1
          rw [add_comm]
          simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
        have Prob : ∀ (n : ℕ) (M' : Model S A) (π : Policy S A) (s : S), rewardLaw M' n π s Set.univ = 1 := by
          intro n
          induction n with
          | zero => intro M' π s; rw [hEval]; simp [pathWeight, pathReward]
          | succ n ih =>
            intro M' π s
            rw [Dec]
            simp only [Set.preimage_univ, ih, mul_one]
            have h1 := PMF.tsum_coe (M'.P 0 s (π 0 (fun _ => s)))
            rwa [tsum_fintype] at h1
        have PI : ∀ (n : ℕ) (M' : Model S A) (π : Policy S A) (s : S),
            MeasureTheory.IsProbabilityMeasure (rewardLaw M' n π s) := fun n M' π s => ⟨Prob n M' π s⟩
        have Cong : ∀ (M' : Model S A) (n : ℕ) (π π' : Policy S A) (s : S),
            (∀ k (h : Fin (k+1) → S), h 0 = s → π k h = π' k h) → rewardLaw M' n π s = rewardLaw M' n π' s := by
          intro M' n π π' s hc
          have hPW : ∀ g : Fin n → S, pathWeight M' π (Fin.cons s g : Fin (n+1) → S) =
              pathWeight M' π' (Fin.cons s g : Fin (n+1) → S) := by
            intro g; unfold pathWeight; apply Finset.prod_congr rfl; intro t _
            rw [hc]; simp [pathPrefix]
          have hPR : ∀ g : Fin n → S, pathReward M' π (Fin.cons s g : Fin (n+1) → S) =
              pathReward M' π' (Fin.cons s g : Fin (n+1) → S) := by
            intro g; unfold pathReward; apply Finset.sum_congr rfl; intro t _
            rw [hc]; simp [pathPrefix]
          unfold rewardLaw
          apply Finset.sum_congr rfl; intro g _
          rw [hPW, hPR]
        have Base : ∀ (M' : Model S A) (π : Policy S A) (s : S), ∀ τ ∈ Set.Icc (0:ℝ) 1,
            quantile (rewardLaw M' 0 π s) τ = 0 := by
          intro M' π s τ hτ
          have hB : ∀ B, rewardLaw M' 0 π s B = B.indicator 1 0 := by
            intro B; rw [hEval]; simp [pathWeight, pathReward]
          have hP := PI 0 M' π s
          apply le_antisymm
          · apply hcrit; intro y hy
            by_cases hτ0 : τ = 0
            · subst hτ0
              obtain ⟨D, hyD, hD⟩ := Q3 _ hP y hy
              rw [hB] at hD
              have hD0 : ¬ (0:ℝ) < D := by
                intro h0; rw [Set.indicator_of_mem (Set.mem_Iio.mpr h0)] at hD; simp at hD
              exact_mod_cast (by linarith [not_lt.mp hD0] : y ≤ 0)
            · have h1 := Q1 _ hP τ hτ0 hτ.2 y hy
              rw [hB] at h1
              by_contra hy0
              have hy0' : (0:ℝ) ≤ y := by
                by_contra h; rw [not_le] at h; exact hy0 (by exact_mod_cast h.le)
              rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy0')] at h1
              have : ENNReal.ofReal τ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hτ.2
              exact absurd (lt_of_lt_of_le h1 this) (lt_irrefl _)
          · apply hcrit; intro y hy
            have hy' : y < 0 := by exact_mod_cast hy
            by_cases hτ0 : τ = 0
            · subst hτ0
              apply Q4 _ hP y
              rw [hB, Set.indicator_of_notMem (by simp; linarith)]
            · apply Q2 _ hP τ hτ0 hτ.2 y
              rw [hB, Set.indicator_of_notMem (by simp; linarith)]
              exact ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hτ.1 (Ne.symm hτ0))
        have hshift : ∀ t, (M.shift t).shift 1 = M.shift (t+1) := by
          intro t; simp [Model.shift, Nat.add_assoc]
        have hshift0 : M.shift 0 = M := by
          cases M; simp [Model.shift]
        have MixM : ∀ (t n : ℕ) (π : Policy S A) (s : S), ∀ τ ∈ Set.Icc (0:ℝ) 1,
            quantile (rewardLaw (M.shift t) (n+1) π s) τ =
              opt (fun i => (M.P t s (π 0 (fun _ => s)) i).toReal)
                (fun i q => quantile (rewardLaw (M.shift (t+1)) n (π.tail s) i) q +
                  ((M.r t s (π 0 (fun _ => s)) i : ℝ) : EReal)) τ := by
          intro t n π s τ hτ
          exact hMix (rewardLaw (M.shift t) (n+1) π s) (fun i => rewardLaw (M.shift (t+1)) n (π.tail s) i)
            (M.P t s (π 0 (fun _ => s))) (fun i => M.r t s (π 0 (fun _ => s)) i) (PI _ _ _ _)
            (fun i => PI _ _ _ _) (by intro B _; rw [Dec, hshift]; rfl) τ hτ
        have hAdmTail : ∀ (t : ℕ) (π : Policy S A) (s : S), (M.shift t).Admissible π →
            (M.shift (t+1)).Admissible (π.tail s) := by
          intro t π s hπ k h
          have := hπ (k+1) (Fin.cons s h)
          rw [← Fin.succ_last, Fin.cons_succ] at this
          simp only [Model.shift, Policy.tail] at this ⊢
          rw [show t + 1 + k = t + (k+1) by omega]
          exact this
        have main : ∀ n : ℕ,
            (∀ (t : ℕ) (π : Policy S A), (M.shift t).Admissible π → ∀ (s : S), ∀ τ ∈ Set.Icc (0:ℝ) 1,
              quantile (rewardLaw (M.shift t) n π s) τ ≤ dpAux M n t s τ) ∧
            (∀ t : ℕ, t + n = T → ∀ (s : S), ∀ τ ∈ Set.Icc (0:ℝ) 1,
              dpAux M n t s τ ≤ quantile (rewardLaw (M.shift t) n (augmentedPolicy act next t τ) s) τ) := by
          intro n
          induction n with
          | zero =>
            constructor
            · intro t π _ s τ hτ; rw [Base _ _ _ τ hτ]; exact le_of_eq rfl
            · intro t _ s τ hτ; rw [Base _ _ _ τ hτ]; exact le_of_eq rfl
          | succ n ih =>
            obtain ⟨ihU, ihL⟩ := ih
            have Ucore : ∀ (t : ℕ) (π : Policy S A), (M.shift t).Admissible π → ∀ (s : S),
                ∀ τ ∈ Set.Icc (0:ℝ) 1, quantile (rewardLaw (M.shift t) (n+1) π s) τ ≤
                  opt (fun i => (M.P t s (π 0 (fun _ => s)) i).toReal)
                    (fun i q => dpAux M n (t+1) i q + ((M.r t s (π 0 (fun _ => s)) i : ℝ) : EReal)) τ := by
              intro t π hπ s τ hτ
              rw [MixM t n π s τ hτ]
              unfold opt
              apply iSup₂_mono; intro q hq
              apply iInf_mono; intro i; apply iInf_mono; intro _
              exact add_le_add (ihU (t+1) (π.tail s) (hAdmTail t π s hπ) i (q i) (hq.1 i)) le_rfl
            have Lcore : ∀ t : ℕ, t + (n+1) = T → ∀ (π : Policy S A) (s : S) (a : A), π 0 (fun _ => s) = a →
                ∀ τ ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Feasible (fun i => (M.P t s a i).toReal) τ,
                (∀ k (h : Fin (k+1) → S) (i : S), h 0 = i →
                  (π.tail s) k h = augmentedPolicy act next (t+1) (q i) k h) →
                (⨅ i, ⨅ (_ : q i ≠ 1), dpAux M n (t+1) i (q i) + ((M.r t s a i : ℝ) : EReal)) ≤
                  quantile (rewardLaw (M.shift t) (n+1) π s) τ := by
              intro t ht π s a ha τ hτ q hq hagree
              subst ha
              rw [MixM t n π s τ hτ]; unfold opt
              refine le_iSup₂_of_le q hq ?_
              apply iInf_mono; intro i; apply iInf_mono; intro _
              refine add_le_add ?_ le_rfl
              rw [Cong (M.shift (t+1)) n (π.tail s) (augmentedPolicy act next (t+1) (q i)) i
                (fun k h hh => hagree k h i hh)]
              exact ihL (t+1) (by omega) i (q i) (hq.1 i)
            constructor
            · intro t π hπ s τ hτ
              refine le_trans (Ucore t π hπ s τ hτ) ?_
              show _ ≤ ⨆ a ∈ M.adm t s, _
              exact le_iSup₂_of_le (π 0 (fun _ => s)) (hπ 0 (fun _ => s)) le_rfl
            · intro t ht s τ hτ
              have htT : t < T := by omega
              obtain ⟨hF, hE⟩ := hsol t htT s τ hτ
              have hdp : dpValue M T (t+1) = dpAux M n (t+1) := by
                funext i q; simp only [dpValue]; rw [show T - (t+1) = n by omega]
              rw [hdp] at hE
              have hV : ∀ a ∈ M.adm t s, opt (fun i => (M.P t s a i).toReal)
                  (fun i q => dpAux M n (t+1) i q + ((M.r t s a i : ℝ) : EReal)) τ ≤ optValueAct M T t s τ a := by
                intro a ha
                unfold opt
                apply iSup₂_le; intro q hq
                let πq : Policy S A := fun k => match k with
                  | 0 => fun h => if h 0 = s then a else act t (h 0) 0
                  | k+1 => fun h => augmentedPolicy act next (t+1) (q (h 1)) k (Fin.tail h)
                have hπq0 : πq 0 (fun _ => s) = a := by simp [πq]
                have hπqadm : (M.shift t).Admissible πq := by
                  intro k h
                  cases k with
                  | zero =>
                    have hl : h (Fin.last 0) = h 0 := congrArg h (Fin.ext (by simp))
                    show (if h 0 = s then a else act t (h 0) 0) ∈ M.adm t (h (Fin.last 0))
                    rw [hl]
                    split_ifs with hh
                    · rw [hh]; exact ha
                    · exact hadm _ _ _
                  | succ k =>
                    show act (t+1+k) (Fin.tail h (Fin.last k)) _ ∈ M.adm (t + (k+1)) (h (Fin.last (k+1)))
                    rw [show t + (k+1) = t+1+k by omega]
                    exact hadm _ _ _
                have hagree : ∀ k (h : Fin (k+1) → S) (i : S), h 0 = i →
                    (πq.tail s) k h = augmentedPolicy act next (t+1) (q i) k h := by
                  intro k h i hi
                  subst hi
                  show augmentedPolicy act next (t+1) (q ((Fin.cons s h : Fin (k+1+1) → S) 1)) k
                    (Fin.tail (Fin.cons s h : Fin (k+1+1) → S)) = _
                  rw [Fin.cons_one, Fin.tail_cons]
                refine le_trans (Lcore t ht πq s a hπq0 τ hτ q hq hagree) ?_
                unfold optValueAct
                rw [show T - t = n+1 by omega]
                exact le_iSup₂_of_le πq hπqadm (le_iSup_of_le hπq0 le_rfl)
              have hV' : optValueAct M T t s τ (act t s τ) ≤ opt (fun i => (M.P t s (act t s τ) i).toReal)
                  (fun i q => dpAux M n (t+1) i q + ((M.r t s (act t s τ) i : ℝ) : EReal)) τ := by
                unfold optValueAct
                rw [show T - t = n+1 by omega]
                apply iSup_le; intro π; apply iSup_le; intro hπ; apply iSup_le; intro hπa
                have := Ucore t π hπ s τ hτ
                rw [hπa] at this
                exact this
              have hagree : ∀ k (h : Fin (k+1) → S) (i : S), h 0 = i →
                  ((augmentedPolicy act next t τ).tail s) k h =
                    augmentedPolicy act next (t+1) (next t s τ i) k h := by
                intro k h i hi
                subst hi
                simp only [Policy.tail, augmentedPolicy]
                rw [show t + (k+1) = t+1+k by omega, ← Fin.succ_last, Fin.cons_succ]
                rw [policyLevel]
                simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
              show (⨆ a ∈ M.adm t s, _) ≤ _
              apply iSup₂_le; intro a ha
              calc _ ≤ optValueAct M T t s τ a := hV a ha
                _ ≤ optValueAct M T t s τ (act t s τ) := hmax t htT s τ hτ a ha
                _ ≤ _ := hV'
                _ = _ := hE.symm
                _ ≤ _ := Lcore t ht (augmentedPolicy act next t τ) s (act t s τ) rfl τ hτ (next t s τ) hF hagree
        have hU := (main T).1 0
        have hL := (main T).2 0 (by simp)
        rw [hshift0] at hU hL
        have hadm0 : M.Admissible (augmentedPolicy act next 0 τ₀) := by
          intro k h
          simp only [augmentedPolicy, Nat.zero_add]
          exact hadm _ _ _
        exact ⟨hadm0, fun π hπ => le_trans (hU π hπ s₀ τ₀ hτ₀) (hL s₀ τ₀ hτ₀),
          le_antisymm (hU _ hadm0 s₀ τ₀ hτ₀) (hL s₀ τ₀ hτ₀)⟩

end QuantileMDP.Supplement

theorem solution : type_of% @QuantileMDP.Supplement.theorem_3_p2o_stage3 := @QuantileMDP.Supplement.theorem_3_p2o_stage3
