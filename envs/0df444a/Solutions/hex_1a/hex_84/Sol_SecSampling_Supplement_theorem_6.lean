-- Prove2me | solution 1 for SecSampling.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:05:10.181974+00:00
-- url     : https://prove2.me/submissions/e38d6d57-d0c5-4db5-b44c-a8b087e5c95b

import Definitions.hex_09.hex_df.Def_SecSampling_AOSp

open Set

namespace SecSampling.Supplement

/-- **Theorem 6** (Correa et al., arXiv:2011.07869v1, §7.2, p.38, PDF p.39). An ordinal,
possibly randomized AOSp algorithm that knows neither the sampling probability `p` nor the size
`n` has zero success guarantee: for every positive epsilon an adversary can choose
`p ∈ (0,1)`, a size, distinct values and a valid sample-dependent online order on which its win
probability is below epsilon.

**Formalization Note.** The algorithm is quantified before `p` and `n`, so it cannot depend on
either. The displayed invariance in the first argument says exactly that it ignores `n`; it may
still use the sample count and complete ordinal history, and may randomize behaviourally. The
conclusion is the epsilon form of a zero infimum and includes every standing assumption of AOSp,
including injective values and a valid adversarial online order. -/
theorem theorem_6_p2o_stage3 :
    ∀ A : SecSampling.Algorithm,
      SecSampling.IsAlgorithm A →
      (∀ (n n' s : ℕ) (h : List (ℕ × ℕ)), A n s h = A n' s h) →
      ∀ ε : ℝ, 0 < ε →
        ∃ p : ℝ, p ∈ Ioo (0 : ℝ) 1 ∧
          ∃ (n : ℕ) (v : Fin n → ℝ) (ord : Finset (Fin n) → List (Fin n)),
            Function.Injective v ∧ SecSampling.IsOnlineOrder ord ∧
              SecSampling.winProb p A v ord < ε := by
                intro A hA hinv ε hε
                set a : ℕ → ℝ := fun j => A 0 0 (List.replicate j (0,0)) with ha_def
                have ha0 : ∀ j, 0 ≤ a j := fun j => (hA 0 0 _).1
                have ha1 : ∀ j, a j ≤ 1 := fun j => (hA 0 0 _).2
                have hn : ∃ n : ℕ, 1 ≤ n ∧ (∏ j ∈ Finset.Ico 1 n, (1 - a j)) * a n < ε / 2 := by
                  by_contra hcon
                  push Not at hcon
                  have key : ∀ N : ℕ, ∏ j ∈ Finset.Ico 1 (N+1), (1 - a j) ≤ 1 - N * (ε/2) := by
                    intro N
                    induction N with
                    | zero => simp
                    | succ N ih =>
                      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ N + 1)]
                      have h3 := hcon (N+1) (by omega)
                      have h4 : (∏ j ∈ Finset.Ico 1 (N+1), (1 - a j)) * (1 - a (N+1))
                          = (∏ j ∈ Finset.Ico 1 (N+1), (1 - a j)) - (∏ j ∈ Finset.Ico 1 (N+1), (1 - a j)) * a (N+1) := by ring
                      rw [h4]
                      push_cast
                      linarith
                  obtain ⟨N, hN⟩ := exists_nat_gt (2/ε)
                  have h1 := key N
                  have h2 : 0 ≤ ∏ j ∈ Finset.Ico 1 (N+1), (1 - a j) :=
                    Finset.prod_nonneg (fun j _ => by linarith [ha1 j])
                  have : (N:ℝ) * (ε/2) > 1 := by
                    rw [div_lt_iff₀ hε] at hN; linarith
                  linarith
                obtain ⟨n, hn1, hnw⟩ := hn
                set w : ℝ := (∏ j ∈ Finset.Ico 1 n, (1 - a j)) * a n with hw_def
                have hw0 : 0 ≤ w := mul_nonneg (Finset.prod_nonneg (fun j _ => by linarith [ha1 j])) (ha0 n)
                set v : Fin n → ℝ := fun i => ((i : ℕ) : ℝ) with hv_def
                set ord : Finset (Fin n) → List (Fin n) :=
                  fun S => (List.finRange n).filter (fun x => decide (x ∉ S)) with hord_def
                set L := List.finRange n with hL
                have hLlen : L.length = n := by simp [hL]
                have hord0 : ord ∅ = L := by simp [hord_def, hL]
                -- bound on stopAtMaxProb
                have hle1 : ∀ (S : Finset (Fin n)) (L' rest seen : List (Fin n)),
                    SecSampling.stopAtMaxProb A v S L' seen rest ≤ 1 := by
                  intro S L' rest
                  induction rest with
                  | nil => intro seen; simp [SecSampling.stopAtMaxProb]
                  | cons x rest ih =>
                    intro seen
                    simp only [SecSampling.stopAtMaxProb]
                    have h1 := hA n S.card (SecSampling.hist v S (seen ++ [x]))
                    have h2 := ih (seen ++ [x])
                    have h3 : (1 - A n S.card (SecSampling.hist v S (seen ++ [x]))) *
                        SecSampling.stopAtMaxProb A v S L' (seen ++ [x]) rest ≤
                        (1 - A n S.card (SecSampling.hist v S (seen ++ [x]))) :=
                      mul_le_of_le_one_right (by linarith) h2
                    split_ifs <;> linarith
                have hwin1 : ∀ S : Finset (Fin n), SecSampling.winOnSample A v S (ord S) ≤ 1 := by
                  intro S
                  unfold SecSampling.winOnSample
                  split_ifs
                  · exact le_refl _
                  · exact hle1 _ _ _ _
                -- history
                have hhist : ∀ j, j ≤ n → SecSampling.hist v ∅ (L.take j) = List.replicate j (0,0) := by
                  intro j hj
                  unfold SecSampling.hist
                  apply List.ext_getElem
                  · simp [hLlen, hj]
                  · intro i h1 h2
                    simp only [List.getElem_ofFn, List.getElem_replicate]
                    unfold SecSampling.rankPair
                    simp only [Finset.filter_empty, Finset.card_empty, Prod.mk.injEq, true_and]
                    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                    intro y hy
                    simp only [decide_eq_true_eq, not_lt]
                    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
                    simp at hk
                    simp [hv_def, hL]
                    omega
                have hrec : ∀ m k, k + m + 1 = n →
                    SecSampling.stopAtMaxProb A v ∅ L (L.take k) (L.drop k)
                      = (∏ j ∈ Finset.Ico (k+1) n, (1 - a j)) * a n := by
                  intro m
                  induction m with
                  | zero =>
                    intro k hk
                    have hkL : k < L.length := by omega
                    rw [List.drop_eq_getElem_cons hkL]
                    simp only [SecSampling.stopAtMaxProb]
                    rw [List.take_append_getElem hkL, hhist (k+1) (by omega)]
                    have hdrop : L.drop (k+1) = [] := List.drop_eq_nil_of_le (by omega)
                    rw [hdrop]
                    simp only [SecSampling.stopAtMaxProb, mul_zero, add_zero]
                    have hmax : ∀ y ∈ L, v y ≤ v L[k] := by
                      intro y _
                      simp only [hv_def, hL, List.getElem_finRange]
                      have := y.isLt
                      exact_mod_cast (by omega : (y:ℕ) ≤ k)
                    rw [if_pos hmax]
                    have hk1 : k + 1 = n := by omega
                    rw [hk1, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.card_empty, hinv n 0 0]
                  | succ m ih =>
                    intro k hk
                    have hkL : k < L.length := by omega
                    rw [List.drop_eq_getElem_cons hkL]
                    simp only [SecSampling.stopAtMaxProb]
                    rw [List.take_append_getElem hkL, hhist (k+1) (by omega), ih (k+1) (by omega)]
                    have hmax : ¬ ∀ y ∈ L, v y ≤ v L[k] := by
                      intro h
                      have h' := h ⟨n-1, by omega⟩ (by simp [hL])
                      simp only [hv_def, hL, List.getElem_finRange] at h'
                      have h'' : ((n-1 : ℕ) : ℝ) ≤ (k : ℝ) := by simpa using h'
                      have : n - 1 ≤ k := by exact_mod_cast h''
                      omega
                    rw [if_neg hmax, zero_add, Finset.card_empty, hinv n 0 0,
                      Finset.prod_eq_prod_Ico_succ_bot (by omega : k+1 < n)]
                    ring
                have hwin0 : SecSampling.winOnSample A v ∅ (ord ∅) = w := by
                  rw [hord0]
                  unfold SecSampling.winOnSample
                  have hne : L ≠ [] := by
                    intro h; have := congrArg List.length h; simp [hLlen] at this; omega
                  rw [if_neg hne]
                  have := hrec (n-1) 0 (by omega)
                  simpa using this
                set p : ℝ := min (1/2) (ε / (4 * 2^n)) with hp_def
                have hp0 : 0 < p := by positivity
                have hp1 : p ≤ 1/2 := min_le_left _ _
                have hp2 : p ≤ ε / (4 * 2^n) := min_le_right _ _
                refine ⟨p, ⟨hp0, by linarith⟩, n, v, ord, ?_, ?_, ?_⟩
                · intro i j h
                  exact Fin.ext (Nat.cast_injective (R := ℝ) h)
                · intro S
                  refine ⟨(List.nodup_finRange n).filter _, ?_⟩
                  intro x
                  simp [hord_def, hL]
                · have hterm : ∀ S : Finset (Fin n),
                      SecSampling.sampleWeight p S * SecSampling.winOnSample A v S (ord S)
                        ≤ (if S = ∅ then w else 0) + p := by
                    intro S
                    by_cases hS : S = ∅
                    · subst hS
                      rw [if_pos rfl, hwin0]
                      unfold SecSampling.sampleWeight
                      simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero]
                      have : (1 - p)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
                      nlinarith
                    · rw [if_neg hS, zero_add]
                      have hc : S.card ≠ 0 := by
                        intro h; exact hS (Finset.card_eq_zero.mp h)
                      have hsw0 : 0 ≤ SecSampling.sampleWeight p S := by
                        unfold SecSampling.sampleWeight
                        exact mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _)
                      have hsw : SecSampling.sampleWeight p S ≤ p := by
                        unfold SecSampling.sampleWeight
                        have e1 : p ^ S.card ≤ p := pow_le_of_le_one hp0.le (by linarith) hc
                        have e2 : (1 - p) ^ (n - S.card) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
                        have e3 : 0 ≤ (1 - p) ^ (n - S.card) := pow_nonneg (by linarith) _
                        calc p ^ S.card * (1 - p) ^ (n - S.card) ≤ p * 1 :=
                              mul_le_mul e1 e2 e3 hp0.le
                          _ = p := mul_one p
                      have := hwin1 S
                      calc SecSampling.sampleWeight p S * SecSampling.winOnSample A v S (ord S)
                          ≤ SecSampling.sampleWeight p S * 1 := mul_le_mul_of_nonneg_left this hsw0
                        _ ≤ p := by linarith
                  unfold SecSampling.winProb
                  calc ∑ S : Finset (Fin n), SecSampling.sampleWeight p S * SecSampling.winOnSample A v S (ord S)
                      ≤ ∑ S : Finset (Fin n), ((if S = ∅ then w else 0) + p) := Finset.sum_le_sum (fun S _ => hterm S)
                    _ = w + 2^n * p := by
                      rw [Finset.sum_add_distrib]
                      simp [Finset.card_univ, Fintype.card_finset]
                    _ < ε := by
                      have : (2:ℝ)^n * p ≤ ε / 4 := by
                        calc (2:ℝ)^n * p ≤ 2^n * (ε / (4 * 2^n)) := by gcongr
                          _ = ε / 4 := by field_simp
                      linarith

end SecSampling.Supplement

theorem solution : type_of% @SecSampling.Supplement.theorem_6_p2o_stage3 := @SecSampling.Supplement.theorem_6_p2o_stage3
