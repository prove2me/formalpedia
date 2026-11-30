-- Prove2me | solution 1 for StochSQP.Vanishing.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:43.04493+00:00
-- url     : https://prove2.me/submissions/a247421e-4938-404d-ade5-d1704a3a8db8

import Mathlib
import Definitions.hex_9f.hex_c7.Def_StochSQP_Vanishing_Supplement_Stochastic

open StochSQP
open StochSQP.Vanishing
open StochSQP.Vanishing.Supplement

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

theorem solution
    {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Problem n m) (A : Params) (M : Process Ω n m)
    (X : Set (E n)) (κH ζH t pτ : ℝ)
    (hmodel : StochasticModel P A M μ X κH ζH)
    (h6 : Assumption6 P A M μ t pτ)
    : (cond μ (lowerEvent P A M t)) (finiteOpportunities P A M) = 1 := by
      classical
      obtain ⟨hA, hA1, hC, hGM, hβ, hrun⟩ := hmodel
      obtain ⟨ht, hp, hp1, hlow, hconst, hred⟩ := h6
      have hτ₀ : 0 < A.τ₀ := hA.2.2.1
      have hετ : 0 < A.ετ := hA.2.2.2.2.2.2.2.2.2.2.2.1
      have hετ1 : A.ετ < 1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hlowU : lowerEvent P A M t = Set.univ := by
        ext ω; simp only [Set.mem_univ, iff_true]; exact hlow ω
      -- measurability
      have hτm : ∀ k, Measurable (fun ω => (M.path ω).τ k) := by
        intro k
        obtain ⟨F, hF, hFeq⟩ := (hC k).2.2.1
        have hg : Measurable (fun ω => fun i : Fin (k+1) => (M.path ω).g i.val) :=
          measurable_pi_lambda _ (fun i => (hC i.val).1)
        have : (fun ω => (M.path ω).τ k) = (fun z => z.2.2.2.2.1) ∘ F ∘
            (fun ω => fun i : Fin (k+1) => (M.path ω).g i.val) := by
          funext ω
          simp only [Function.comp]
          rw [← hFeq ω]
        rw [this]
        exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp measurable_snd)))).comp (hF.comp hg)
      have hprevm : ∀ k, Measurable (fun ω => prev (M.path ω).τ A.τ₀ k) := by
        intro k
        cases k with
        | zero => exact measurable_const
        | succ k => exact hτm k
      have hPOm : ∀ k, MeasurableSet (previousOpportunity P A M k) := fun k =>
        measurableSet_lt (hC k).2.2.2 (ENNReal.measurable_ofReal.comp (hprevm k))
      have hRm : ∀ k, MeasurableSet (reduction A M k) := fun k =>
        measurableSet_lt (hτm k) (hprevm k)
      have hWm : ∀ k, Measurable (fun ω => W A M k ω) := by
        intro k
        unfold W
        exact Finset.measurable_sum _ (fun i _ => Measurable.ite (hRm i) measurable_const measurable_const)
      have hQset : ∀ k b, MeasurableSet {ω | Q P A M k ω = b} := by
        intro k b
        cases b
        · simp only [Q, decide_eq_false_iff_not]; exact (hPOm k).compl
        · simp only [Q, decide_eq_true_eq]; exact hPOm k
      have hnodem : ∀ k q w, MeasurableSet (node P A M k q w) := by
        intro k q w
        have : node P A M k q w = ⋂ i, ⋂ (_ : i ≤ k),
            ({ω | Q P A M i ω = q i} ∩ {ω | W A M i ω = w i}) := by
          ext ω; simp [node]
        rw [this]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          (hQset i (q i)).inter (hWm i (measurableSet_singleton (w i)))
      -- deterministic facts
      have htau : ∀ ω k, (M.path ω).τ k = prev (M.path ω).τ A.τ₀ k ∨
          ((M.path ω).τ k ≤ (1 - A.ετ) * prev (M.path ω).τ A.τ₀ k ∧
            (M.path ω).τ k < prev (M.path ω).τ A.τ₀ k) := by
        intro ω k
        obtain ⟨-, -, -, -, -, -, -, -, hd0, hdne, -⟩ := (hrun ω).1 k
        by_cases hd : (M.path ω).d k = 0
        · left; exact (hd0 hd).1
        · obtain ⟨⟨h1, h2⟩, -⟩ := hdne hd
          rcases le_or_gt (⟪(M.path ω).g k, (M.path ω).d k⟫_ℝ +
              ⟪(M.path ω).u k, (M.path ω).H k ((M.path ω).u k)⟫_ℝ) 0 with hb | hb
          · left; exact h1 hb
          · have h2' := h2 hb
            dsimp only at h2'
            obtain ⟨h3, h4⟩ := h2'
            have key : ∀ T : ℝ, (prev (M.path ω).τ A.τ₀ k ≤ T → (M.path ω).τ k = prev (M.path ω).τ A.τ₀ k) →
                (T < prev (M.path ω).τ A.τ₀ k →
                  (M.path ω).τ k = min ((1 - A.ετ) * prev (M.path ω).τ A.τ₀ k) T) →
                ((M.path ω).τ k = prev (M.path ω).τ A.τ₀ k ∨
                  ((M.path ω).τ k ≤ (1 - A.ετ) * prev (M.path ω).τ A.τ₀ k ∧
                    (M.path ω).τ k < prev (M.path ω).τ A.τ₀ k)) := by
              intro T g3 g4
              rcases le_or_gt (prev (M.path ω).τ A.τ₀ k) T with h | h
              · left; exact g3 h
              · right; rw [g4 h]
                exact ⟨min_le_left _ _, lt_of_le_of_lt (min_le_right _ _) h⟩
            exact key _ h3 h4
      have hWs : ∀ k ω, W A M (k+1) ω = W A M k ω + if ω ∈ reduction A M k then 1 else 0 := by
        intro k ω
        simp only [W, Finset.sum_range_succ]
      have hW0 : ∀ ω, W A M 0 ω = 0 := by intro ω; simp [W]
      have hq0 : 0 ≤ 1 - A.ετ := by linarith
      have hq1 : 1 - A.ετ ≤ 1 := by linarith
      have hbound : ∀ ω k, max (prev (M.path ω).τ A.τ₀ k) 0 ≤ (1 - A.ετ) ^ (W A M k ω) * A.τ₀ := by
        intro ω k
        induction k with
        | zero => simp [prev, hW0, le_of_lt hτ₀]
        | succ k ih =>
          rw [hWs]
          show max ((M.path ω).τ k) 0 ≤ _
          rcases htau ω k with h | ⟨h1, h2⟩
          · have hn : ω ∉ reduction A M k := by simp [reduction, h]
            rw [if_neg hn, add_zero, h]; exact ih
          · have hr : ω ∈ reduction A M k := h2
            rw [if_pos hr, pow_succ]
            have hm : 0 ≤ (1 - A.ετ) ^ (W A M k ω) := pow_nonneg hq0 _
            apply max_le
            · have := le_max_left (prev (M.path ω).τ A.τ₀ k) 0
              nlinarith
            · positivity
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (div_pos ht hτ₀) (by linarith : 1 - A.ετ < 1)
      have hRt : (1 - A.ετ) ^ R * A.τ₀ < t := by rwa [lt_div_iff₀ hτ₀] at hR
      have hWlt : ∀ ω k, ω ∈ previousOpportunity P A M k → W A M k ω < R := by
        intro ω k hω
        by_contra hge
        rw [not_lt] at hge
        have h1 : ENNReal.ofReal t ≤ trueTrial P A (M.path ω) k := hlow ω k
        have h2 : ENNReal.ofReal t < ENNReal.ofReal (prev (M.path ω).τ A.τ₀ k) := lt_of_le_of_lt h1 hω
        have h3 : t < prev (M.path ω).τ A.τ₀ k := (ENNReal.ofReal_lt_ofReal_iff'.mp h2).1
        have h4 := hbound ω k
        have h5 : (1 - A.ετ) ^ (W A M k ω) ≤ (1 - A.ετ) ^ R := pow_le_pow_of_le_one hq0 hq1 hge
        have h7 := mul_le_mul_of_nonneg_right h5 hτ₀.le
        have := le_max_left (prev (M.path ω).τ A.τ₀ k) 0
        linarith
      -- constants
      obtain ⟨r, a, hpr, h2a, ha1⟩ : ∃ r a : ENNReal, r + ENNReal.ofReal pτ = 1 ∧ 2 * a = 1 + r ∧ a < 1 := by
        refine ⟨ENNReal.ofReal (1 - pτ), ENNReal.ofReal (1 - pτ / 2), ?_, ?_, ?_⟩
        · rw [← ENNReal.ofReal_add (by linarith) hp.le]; simp
        · rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            show (1 : ENNReal) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
          congr 1; ring
        · rw [ENNReal.ofReal_lt_one]; linarith
      obtain ⟨Ev, hEv⟩ : ∃ Ev : ℕ → ℕ → ℕ → Set Ω, ∀ k m j ω, ω ∈ Ev k m j ↔
          j ≤ ∑ i ∈ Finset.range m, if ω ∈ previousOpportunity P A M (k + i) then 1 else 0 :=
        ⟨fun k m j => {ω | j ≤ ∑ i ∈ Finset.range m,
          if ω ∈ previousOpportunity P A M (k + i) then 1 else 0}, fun _ _ _ _ => Iff.rfl⟩
      have hcount : ∀ k m ω, (∑ i ∈ Finset.range (m+1),
          if ω ∈ previousOpportunity P A M (k + i) then 1 else 0) =
          (if ω ∈ previousOpportunity P A M k then 1 else 0) + ∑ i ∈ Finset.range m,
            if ω ∈ previousOpportunity P A M (k + 1 + i) then 1 else 0 := by
        intro k m ω
        rw [Finset.sum_range_succ', add_comm, add_zero]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [show k + (i + 1) = k + 1 + i by omega]
      have hmain : ∀ m k (q : ℕ → Bool) (w : ℕ → ℕ) j,
          μ (node P A M k q w ∩ Ev k m j) ≤ a ^ j * 2 ^ (R - w k) * μ (node P A M k q w) := by
        intro m
        induction m with
        | zero =>
          intro k q w j
          rcases j with _ | j
          · calc μ (node P A M k q w ∩ Ev k 0 0) ≤ μ (node P A M k q w) :=
                  measure_mono Set.inter_subset_left
              _ ≤ a ^ 0 * 2 ^ (R - w k) * μ (node P A M k q w) := by
                  rw [pow_zero, one_mul]
                  exact le_mul_of_one_le_left (zero_le) (one_le_pow₀ one_le_two)
          · have : node P A M k q w ∩ Ev k 0 (j+1) = ∅ := by
              ext ω; simp [hEv]
            rw [this, measure_empty]; exact zero_le
        | succ m ih =>
          intro k q w j
          set N := node P A M k q w with hN
          have hNmem : ∀ ω ∈ N, Q P A M k ω = q k ∧ W A M k ω = w k := fun ω hω => hω k le_rfl
          have hv : ∀ v jj, μ (N ∩ {ω | W A M (k+1) ω = v} ∩ Ev (k+1) m jj) ≤
              a ^ jj * 2 ^ (R - v) * μ (N ∩ {ω | W A M (k+1) ω = v}) := by
            intro v jj
            have hsplit : ∀ b : Bool, node P A M (k+1) (Function.update q (k+1) b)
                (Function.update w (k+1) v) =
                N ∩ {ω | W A M (k+1) ω = v} ∩ {ω | Q P A M (k+1) ω = b} := by
              intro b; ext ω
              simp only [hN, node, Set.mem_setOf_eq, Set.mem_inter_iff]
              constructor
              · intro h
                refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
                · have := h i (by omega)
                  rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at this
                · have := (h (k+1) le_rfl).2; rwa [Function.update_self] at this
                · have := (h (k+1) le_rfl).1; rwa [Function.update_self] at this
              · rintro ⟨⟨h1, h2⟩, h3⟩ i hi
                rcases Nat.lt_or_ge i (k+1) with hik | hik
                · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  exact h1 i (by omega)
                · obtain rfl : i = k+1 := by omega
                  rw [Function.update_self, Function.update_self]; exact ⟨h3, h2⟩
            have hunion : N ∩ {ω | W A M (k+1) ω = v} =
                node P A M (k+1) (Function.update q (k+1) true) (Function.update w (k+1) v) ∪
                node P A M (k+1) (Function.update q (k+1) false) (Function.update w (k+1) v) := by
              rw [hsplit, hsplit, ← Set.inter_union_distrib_left]
              ext ω
              simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
              constructor
              · intro h; refine ⟨h, ?_⟩; cases Q P A M (k+1) ω <;> simp
              · intro h; exact h.1
            have hdisj : Disjoint
                (node P A M (k+1) (Function.update q (k+1) true) (Function.update w (k+1) v))
                (node P A M (k+1) (Function.update q (k+1) false) (Function.update w (k+1) v)) := by
              rw [hsplit, hsplit, Set.disjoint_left]
              rintro ω ⟨_, h1⟩ ⟨_, h2⟩
              simp only [Set.mem_setOf_eq] at h1 h2
              rw [h1] at h2; exact Bool.noConfusion h2
            have e1 := ih (k+1) (Function.update q (k+1) true) (Function.update w (k+1) v) jj
            have e2 := ih (k+1) (Function.update q (k+1) false) (Function.update w (k+1) v) jj
            rw [Function.update_self] at e1 e2
            calc μ (N ∩ {ω | W A M (k+1) ω = v} ∩ Ev (k+1) m jj)
                = μ ((node P A M (k+1) (Function.update q (k+1) true) (Function.update w (k+1) v) ∩
                      Ev (k+1) m jj) ∪
                    (node P A M (k+1) (Function.update q (k+1) false) (Function.update w (k+1) v) ∩
                      Ev (k+1) m jj)) := by rw [hunion, Set.union_inter_distrib_right]
              _ ≤ _ := measure_union_le _ _
              _ ≤ _ := add_le_add e1 e2
              _ = a ^ jj * 2 ^ (R - v) *
                  (μ (node P A M (k+1) (Function.update q (k+1) true) (Function.update w (k+1) v)) +
                   μ (node P A M (k+1) (Function.update q (k+1) false) (Function.update w (k+1) v))) := by
                  ring
              _ = a ^ jj * 2 ^ (R - v) * μ (N ∩ {ω | W A M (k+1) ω = v}) := by
                  rw [hunion, measure_union hdisj (hnodem _ _ _)]
          have hWsplit : ∀ ω ∈ N, W A M (k+1) ω = w k ∨ W A M (k+1) ω = w k + 1 := by
            intro ω hω
            rw [hWs, (hNmem ω hω).2]
            split_ifs <;> simp
          have hWm' : ∀ v, MeasurableSet {ω | W A M (k+1) ω = v} := fun v =>
            hWm (k+1) (measurableSet_singleton v)
          have hsum : μ N = μ (N ∩ {ω | W A M (k+1) ω = w k}) +
              μ (N ∩ {ω | W A M (k+1) ω = w k + 1}) := by
            rw [← measure_union _ ((hnodem _ _ _).inter (hWm' _))]
            · congr 1
              ext ω
              simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
              constructor
              · intro h; rcases hWsplit ω h with h' | h'
                · left; exact ⟨h, h'⟩
                · right; exact ⟨h, h'⟩
              · rintro (h | h) <;> exact h.1
            · rw [Set.disjoint_left]
              rintro ω ⟨_, h1⟩ ⟨_, h2⟩
              simp only [Set.mem_setOf_eq] at h1 h2
              omega
          rcases j with _ | j
          · calc μ (N ∩ Ev k (m+1) 0) ≤ μ N := measure_mono Set.inter_subset_left
              _ ≤ a ^ 0 * 2 ^ (R - w k) * μ N := by
                  rw [pow_zero, one_mul]
                  exact le_mul_of_one_le_left zero_le (one_le_pow₀ one_le_two)
          cases hqk : q k
          · -- no opportunity at k
            have hsub : N ∩ Ev k (m+1) (j+1) ⊆
                (N ∩ {ω | W A M (k+1) ω = w k} ∩ Ev (k+1) m (j+1)) ∪
                (N ∩ {ω | W A M (k+1) ω = w k + 1} ∩ Ev (k+1) m (j+1)) := by
              rintro ω ⟨hωN, hωE⟩
              have hnp : ω ∉ previousOpportunity P A M k := by
                have := (hNmem ω hωN).1
                rw [hqk] at this
                simpa [Q] using this
              rw [hEv, hcount, if_neg hnp, zero_add] at hωE
              rcases hWsplit ω hωN with h | h
              · left; exact ⟨⟨hωN, h⟩, (hEv _ _ _ _).mpr hωE⟩
              · right; exact ⟨⟨hωN, h⟩, (hEv _ _ _ _).mpr hωE⟩
            have hpow : (2 : ENNReal) ^ (R - (w k + 1)) ≤ 2 ^ (R - w k) :=
              pow_le_pow_right₀ one_le_two (by omega)
            calc μ (N ∩ Ev k (m+1) (j+1)) ≤ _ := measure_mono hsub
              _ ≤ _ := measure_union_le _ _
              _ ≤ _ := add_le_add (hv _ _) (hv _ _)
              _ ≤ a ^ (j+1) * 2 ^ (R - w k) * μ (N ∩ {ω | W A M (k+1) ω = w k}) +
                  a ^ (j+1) * 2 ^ (R - w k) * μ (N ∩ {ω | W A M (k+1) ω = w k + 1}) := by
                  gcongr
              _ = a ^ (j+1) * 2 ^ (R - w k) * μ N := by rw [hsum]; ring
          · -- opportunity at k
            by_cases hNe : μ N = 0
            · rw [measure_mono_null Set.inter_subset_left hNe]; exact zero_le
            obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hNe
            have hpo : ∀ ω ∈ N, ω ∈ previousOpportunity P A M k := by
              intro ω hω
              have := (hNmem ω hω).1
              rw [hqk] at this
              simpa [Q] using this
            have hwR : w k < R := by
              rw [← (hNmem ω₀ hω₀).2]; exact hWlt ω₀ k (hpo ω₀ hω₀)
            have hCN : lowerEvent P A M t ∩ N ∩ previousOpportunity P A M k = N := by
              rw [hlowU, Set.univ_inter]
              exact Set.inter_eq_left.mpr (fun ω hω => hpo ω hω)
            have hNred : N ∩ reduction A M k = N ∩ {ω | W A M (k+1) ω = w k + 1} := by
              ext ω
              simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
              constructor
              · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [hWs, if_pos h2, (hNmem ω h1).2]
              · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
                by_contra hc
                rw [hWs, if_neg hc, (hNmem ω h1).2] at h2; omega
            have hX : ENNReal.ofReal pτ * μ N ≤ μ (N ∩ {ω | W A M (k+1) ω = w k + 1}) := by
              have h := hred k q w
              dsimp only at h
              rw [← hN, hCN] at h
              have h' := h hNe
              rw [cond_apply (hnodem _ _ _), ← hN, hNred] at h'
              calc ENNReal.ofReal pτ * μ N
                  ≤ ((μ N)⁻¹ * μ (N ∩ {ω | W A M (k+1) ω = w k + 1})) * μ N := by gcongr
                _ = μ (N ∩ {ω | W A M (k+1) ω = w k + 1}) * ((μ N)⁻¹ * μ N) := by ring
                _ = μ (N ∩ {ω | W A M (k+1) ω = w k + 1}) := by
                  rw [ENNReal.inv_mul_cancel hNe (measure_ne_top _ _), mul_one]
            have hY : μ (N ∩ {ω | W A M (k+1) ω = w k}) ≤ r * μ N := by
              apply ENNReal.le_of_add_le_add_right
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ N))
              calc μ (N ∩ {ω | W A M (k+1) ω = w k}) + ENNReal.ofReal pτ * μ N
                  ≤ μ (N ∩ {ω | W A M (k+1) ω = w k}) + μ (N ∩ {ω | W A M (k+1) ω = w k + 1}) := by
                    gcongr
                _ = μ N := hsum.symm
                _ = (r + ENNReal.ofReal pτ) * μ N := by rw [hpr, one_mul]
                _ = r * μ N + ENNReal.ofReal pτ * μ N := by ring
            have hsub : N ∩ Ev k (m+1) (j+1) ⊆
                (N ∩ {ω | W A M (k+1) ω = w k} ∩ Ev (k+1) m j) ∪
                (N ∩ {ω | W A M (k+1) ω = w k + 1} ∩ Ev (k+1) m j) := by
              rintro ω ⟨hωN, hωE⟩
              rw [hEv, hcount, if_pos (hpo ω hωN)] at hωE
              have hωE' : j ≤ ∑ i ∈ Finset.range m,
                  if ω ∈ previousOpportunity P A M (k + 1 + i) then 1 else 0 := by omega
              rcases hWsplit ω hωN with h | h
              · left; exact ⟨⟨hωN, h⟩, (hEv _ _ _ _).mpr hωE'⟩
              · right; exact ⟨⟨hωN, h⟩, (hEv _ _ _ _).mpr hωE'⟩
            have h2pow : (2 : ENNReal) ^ (R - w k) = 2 * 2 ^ (R - (w k + 1)) := by
              rw [show R - w k = (R - (w k + 1)) + 1 by omega, pow_succ]; ring
            calc μ (N ∩ Ev k (m+1) (j+1)) ≤ _ := measure_mono hsub
              _ ≤ _ := measure_union_le _ _
              _ ≤ _ := add_le_add (hv _ _) (hv _ _)
              _ = a ^ j * 2 ^ (R - (w k + 1)) * (μ (N ∩ {ω | W A M (k+1) ω = w k}) +
                  (μ (N ∩ {ω | W A M (k+1) ω = w k}) +
                    μ (N ∩ {ω | W A M (k+1) ω = w k + 1}))) := by rw [h2pow]; ring
              _ = a ^ j * 2 ^ (R - (w k + 1)) * (μ (N ∩ {ω | W A M (k+1) ω = w k}) + μ N) := by
                  rw [← hsum]
              _ ≤ a ^ j * 2 ^ (R - (w k + 1)) * (r * μ N + μ N) := by gcongr
              _ = a ^ j * 2 ^ (R - (w k + 1)) * ((1 + r) * μ N) := by ring
              _ = a ^ (j+1) * 2 ^ (R - w k) * μ N := by rw [← h2a, h2pow]; ring
      have hEv0 : ∀ m j, μ (Ev 0 m j) ≤ a ^ j * 2 ^ R := by
        intro m j
        have hNT := hmain m 0 (fun _ => true) (fun _ => 0) j
        have hNF := hmain m 0 (fun _ => false) (fun _ => 0) j
        simp only [Nat.sub_zero] at hNT hNF
        have hsub : Ev 0 m j ⊆ (node P A M 0 (fun _ => true) (fun _ => 0) ∩ Ev 0 m j) ∪
            (node P A M 0 (fun _ => false) (fun _ => 0) ∩ Ev 0 m j) := by
          intro ω hω
          cases hb : Q P A M 0 ω
          · right
            refine ⟨fun i hi => ?_, hω⟩
            obtain rfl : i = 0 := by omega
            exact ⟨hb, hW0 ω⟩
          · left
            refine ⟨fun i hi => ?_, hω⟩
            obtain rfl : i = 0 := by omega
            exact ⟨hb, hW0 ω⟩
        have hdisj : Disjoint (node P A M 0 (fun _ => true) (fun _ => 0))
            (node P A M 0 (fun _ => false) (fun _ => 0)) := by
          rw [Set.disjoint_left]
          intro ω h1 h2
          have e1 := (h1 0 le_rfl).1
          have e2 := (h2 0 le_rfl).1
          rw [e1] at e2; exact Bool.noConfusion e2
        calc μ (Ev 0 m j) ≤ _ := measure_mono hsub
          _ ≤ _ := measure_union_le _ _
          _ ≤ _ := add_le_add hNT hNF
          _ = a ^ j * 2 ^ R * (μ (node P A M 0 (fun _ => true) (fun _ => 0)) +
                μ (node P A M 0 (fun _ => false) (fun _ => 0))) := by ring
          _ = a ^ j * 2 ^ R * μ (node P A M 0 (fun _ => true) (fun _ => 0) ∪
                node P A M 0 (fun _ => false) (fun _ => 0)) := by
              rw [measure_union hdisj (hnodem _ _ _)]
          _ ≤ a ^ j * 2 ^ R * 1 := by gcongr; exact prob_le_one
          _ = a ^ j * 2 ^ R := mul_one _
      have hG : μ {ω | Set.Infinite {k | ω ∈ previousOpportunity P A M k}} = 0 := by
        have hle : ∀ j, μ {ω | Set.Infinite {k | ω ∈ previousOpportunity P A M k}} ≤
            a ^ j * 2 ^ R := by
          intro j
          have hmono : Monotone (fun m => Ev 0 m j) := by
            intro m1 m2 h ω hω
            rw [hEv] at hω ⊢
            exact le_trans hω (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
              (fun _ _ _ => Nat.zero_le _))
          have hsub : {ω | Set.Infinite {k | ω ∈ previousOpportunity P A M k}} ⊆ ⋃ m, Ev 0 m j := by
            intro ω hω
            obtain ⟨T, hT, hTc⟩ := Set.Infinite.exists_subset_card_eq hω j
            refine Set.mem_iUnion.mpr ⟨T.sup id + 1, ?_⟩
            rw [hEv]
            have hTsub : T ⊆ (Finset.range (T.sup id + 1)).filter
                (fun i => ω ∈ previousOpportunity P A M (0 + i)) := by
              intro i hi
              rw [Finset.mem_filter, Finset.mem_range, zero_add]
              refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), hT hi⟩
            rw [← Finset.card_filter, ← hTc]
            exact Finset.card_le_card hTsub
          calc μ {ω | Set.Infinite {k | ω ∈ previousOpportunity P A M k}}
              ≤ μ (⋃ m, Ev 0 m j) := measure_mono hsub
            _ = ⨆ m, μ (Ev 0 m j) := hmono.measure_iUnion
            _ ≤ a ^ j * 2 ^ R := iSup_le (fun m => hEv0 m j)
        have hlim : Filter.Tendsto (fun j : ℕ => a ^ j * 2 ^ R) Filter.atTop (nhds 0) := by
          have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha1)
            (b := (2 : ENNReal) ^ R) (Or.inr (by simp))
          simpa using this
        exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
      have hsubG : (finiteOpportunities P A M)ᶜ ⊆
          {ω | Set.Infinite {k | ω ∈ previousOpportunity P A M k}} := by
        intro ω hω
        simp only [finiteOpportunities, Set.mem_compl_iff, Set.mem_setOf_eq] at hω
        show Set.Infinite _
        refine Set.Infinite.mono (fun k hk => ?_) hω
        have hk' : trueTrial P A (M.path ω) k < ENNReal.ofReal ((M.path ω).τ k) := hk
        show trueTrial P A (M.path ω) k < ENNReal.ofReal (prev (M.path ω).τ A.τ₀ k)
        refine lt_of_lt_of_le hk' (ENNReal.ofReal_le_ofReal ?_)
        rcases htau ω k with h | ⟨_, h⟩
        · exact h.le
        · exact h.le
      rw [hlowU, cond_univ]
      apply le_antisymm prob_le_one
      calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
        _ = μ (finiteOpportunities P A M ∪ (finiteOpportunities P A M)ᶜ) := by
            rw [Set.union_compl_self]
        _ ≤ μ (finiteOpportunities P A M) + μ (finiteOpportunities P A M)ᶜ := measure_union_le _ _
        _ ≤ μ (finiteOpportunities P A M) + 0 := by
            gcongr
            exact le_of_le_of_eq (measure_mono hsubG) hG
        _ = μ (finiteOpportunities P A M) := add_zero _
