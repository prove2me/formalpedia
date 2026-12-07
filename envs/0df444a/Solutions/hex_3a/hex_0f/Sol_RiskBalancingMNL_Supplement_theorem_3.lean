-- Prove2me | solution 1 for RiskBalancingMNL.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:18:24.064192+00:00
-- url     : https://prove2.me/submissions/16e4f7dd-c529-4dac-8d21-41baf5e38fe2

import Mathlib
import Definitions.hex_56.hex_20.Def_RiskBalancingMNL_Supplement_AsymParams

open RiskBalancingMNL
open RiskBalancingMNL.Supplement

/-- **Theorem 3 (Sequence of Markups and Adjusted Markups)**, Li & Webster, *Optimizing
Risk-balancing Return under Discrete Choice Models*, SSRN 3959428 (PDF of 2021-11-14), p.16: with
products indexed so that `b̂₁ ≥ b̂₂ ≥ … ≥ b̂ₙ` (p.14), the optimal markups satisfy
`m*₁ ≤ … ≤ m*ₙ` and the optimal adjusted markups `m̌*ⱼ = m*ⱼ − 1/b̂ⱼ` satisfy `m̌*₁ ≥ … ≥ m̌*ₙ`.

Stated for `λ ∈ (0, 1)` and every optimal markup vector `m` that satisfies Assumption 1.

**Formalization Note** The indexing convention of p.14 is the hypothesis `Antitone P.bHat`.
Assumption 1 is encoded as in `theorem_2`. -/
theorem solution {n : ℕ} (P : AsymParams n) (hord : Antitone P.bHat) (lam : ℝ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (m : Fin n → ℝ) (hm : P.IsOptimal lam m)
    (hA1 : ∀ i, lam * m i ≤ P.profit m) :
    Monotone m ∧ Antitone (P.adjMarkup m) := by
      obtain ⟨hfeas, hopt⟩ := hm
      have hb := P.hb
      have hbinv : ∀ i j : Fin n, i ≤ j → 1 / P.bHat i ≤ 1 / P.bHat j := fun i j hij =>
        one_div_le_one_div_of_le (hb j) (hord hij)
      have hSpos : ∀ m' : Fin n → ℝ, 0 < ∑ k, P.attraction m' k + 1 := fun m' => by
        have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
          (Real.exp_pos (P.aHat k - P.bHat k * P.c k - P.bHat k * m' k)).le)
        simp only [AsymParams.attraction]; linarith
      have hqpos : ∀ i, 0 < P.share m i := fun i => by
        unfold AsymParams.share FlagshipMEA.Monopoly.logitShare
        exact div_pos (Real.exp_pos _) (hSpos m)
      rcases hfeas.lt_or_eq with hπ | hπ
      · set p := P.profit m with hp
        set g := P.spread m with hg
        have foc : ∀ j, 2 * p * (1 - P.bHat j * m j + P.bHat j * p)
            = lam * (2 * m j - P.bHat j * m j ^ 2 + P.bHat j * g) := by
          intro j
          let u : ℝ → Fin n → ℝ := fun s => Function.update m j s
          have hu0 : u (m j) = m := Function.update_eq_self j m
          let E : ℝ → Fin n → ℝ := fun s i => Real.exp (P.aHat i - P.bHat i * P.c i - P.bHat i * u s i)
          let S : ℝ → ℝ := fun s => ∑ i, E s i + 1
          let N : ℝ → ℝ := fun s => ∑ i, u s i * E s i
          let G : ℝ → ℝ := fun s => ∑ i, u s i ^ 2 * E s i
          have hS : ∀ s, 0 < S s := fun s => hSpos (u s)
          have hprof : ∀ s, P.profit (u s) = N s / S s := by
            intro s
            simp only [AsymParams.profit, AsymParams.share, FlagshipMEA.Monopoly.logitShare,
              AsymParams.attraction, N, S, E, Finset.sum_div, mul_div_assoc]
          have hspr : ∀ s, P.spread (u s) = G s / S s := by
            intro s
            simp only [AsymParams.spread, AsymParams.share, FlagshipMEA.Monopoly.logitShare,
              AsymParams.attraction, G, S, E, Finset.sum_div, mul_div_assoc]
          have hdu : ∀ i, HasDerivAt (fun s => u s i) (if i = j then 1 else 0) (m j) := by
            intro i
            by_cases h : i = j
            · subst h
              simp only [u, Function.update_self, if_true]
              exact hasDerivAt_id _
            · simp only [u, Function.update_of_ne h, h, if_false]
              exact hasDerivAt_const _ _
          have hdE : ∀ i, HasDerivAt (fun s => E s i)
              (E (m j) i * (-(P.bHat i) * (if i = j then 1 else 0))) (m j) := by
            intro i
            have h1 : HasDerivAt (fun s => P.aHat i - P.bHat i * P.c i - P.bHat i * u s i)
                (0 - P.bHat i * (if i = j then 1 else 0)) (m j) :=
              (hasDerivAt_const _ _).sub ((hdu i).const_mul _)
            exact h1.exp.congr_deriv (by simp only [E]; ring)
          have hdS : HasDerivAt S (E (m j) j * (-(P.bHat j))) (m j) := by
            have h1 : HasDerivAt (fun s => ∑ i, E s i)
                (∑ i, E (m j) i * (-(P.bHat i) * (if i = j then 1 else 0))) (m j) :=
              HasDerivAt.fun_sum (fun i _ => hdE i)
            exact (h1.add_const 1).congr_deriv (by simp [mul_ite, Finset.sum_ite_eq'])
          have hdN : HasDerivAt N (E (m j) j + m j * (E (m j) j * (-(P.bHat j)))) (m j) := by
            have h1 : HasDerivAt (fun s => ∑ i, u s i * E s i)
                (∑ i, ((if i = j then 1 else 0) * E (m j) i +
                  u (m j) i * (E (m j) i * (-(P.bHat i) * (if i = j then 1 else 0))))) (m j) :=
              HasDerivAt.fun_sum (fun i _ => (hdu i).mul (hdE i))
            refine h1.congr_deriv ?_
            rw [hu0]
            simp [mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_add_distrib]
          have hdG : HasDerivAt G (2 * m j * E (m j) j + m j ^ 2 * (E (m j) j * (-(P.bHat j)))) (m j) := by
            have h1 : HasDerivAt (fun s => ∑ i, u s i ^ 2 * E s i)
                (∑ i, (((2:ℕ) * u (m j) i ^ (2 - 1) * (if i = j then 1 else 0)) * E (m j) i +
                  u (m j) i ^ 2 * (E (m j) i * (-(P.bHat i) * (if i = j then 1 else 0))))) (m j) :=
              HasDerivAt.fun_sum (fun i _ => ((hdu i).pow 2).mul (hdE i))
            refine h1.congr_deriv ?_
            rw [hu0]
            simp [mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_add_distrib]
          have hdf := ((hdN.div hdS (hS _).ne').pow 2).sub ((hdG.div hdS (hS _).ne').const_mul lam)
          have hcont : ContinuousAt (fun s => N s / S s) (m j) := (hdN.div hdS (hS _).ne').continuousAt
          have hpos : 0 < N (m j) / S (m j) := by rw [← hprof, hu0]; exact hπ
          have hmax : IsLocalMax (fun s => (N s / S s) ^ 2 - lam * (G s / S s)) (m j) := by
            have hev := hcont.eventually (lt_mem_nhds hpos)
            filter_upwards [hev] with s hs
            have h2 := hopt (u s) (by unfold AsymParams.Feasible; rw [hprof]; exact hs.le)
            rw [← hu0] at h2
            simp only [AsymParams.objective, hprof, hspr] at h2
            exact h2
          have h0 := hmax.hasDerivAt_eq_zero hdf
          have hN : p = N (m j) / S (m j) := by rw [← hprof, hu0]
          have hG : g = G (m j) / S (m j) := by rw [← hspr, hu0]
          have hev : 0 < E (m j) j := Real.exp_pos _
          have hSv := hS (m j)
          rw [Pi.div_apply] at h0
          norm_num at h0
          generalize N (m j) = Nv at *
          generalize S (m j) = Sv at *
          generalize G (m j) = Gv at *
          generalize E (m j) j = ev at *
          have hNv : Nv = p * Sv := by rw [hN]; field_simp
          have hGv : Gv = g * Sv := by rw [hG]; field_simp
          subst hNv hGv
          have key : ev / Sv * (2 * p * (1 - P.bHat j * m j + P.bHat j * p)
              - lam * (2 * m j - P.bHat j * m j ^ 2 + P.bHat j * g)) = 0 := by
            rw [← h0]; field_simp; ring
          rcases mul_eq_zero.1 key with h | h
          · exact absurd h (div_pos hev hSv).ne'
          · linarith
        have hy : ∀ k, (p + lam * (1 / P.bHat k) - lam * m k) ^ 2
            = lam ^ 2 * (1 / P.bHat k) ^ 2 + (p ^ 2 - lam * (2 * p ^ 2 - lam * g)) := by
          intro k
          have hbk := hb k
          have hf := foc k
          have ht : P.bHat k * (1 / P.bHat k) = 1 := by field_simp
          generalize 1 / P.bHat k = t at *
          linear_combination (lam * t) * hf - (lam * (lam * m k ^ 2 - 2 * p * m k + 2 * p ^ 2 - lam * g) ) * ht
        have hylb : ∀ k, lam * (1 / P.bHat k) ≤ p + lam * (1 / P.bHat k) - lam * m k := by
          intro k; have := hA1 k; linarith
        have hYle : ∀ i j : Fin n, i ≤ j → p + lam * (1 / P.bHat i) - lam * m i
            ≤ p + lam * (1 / P.bHat j) - lam * m j := by
          intro i j hij
          have ht := hbinv i j hij
          have hti := one_div_pos.2 (hb i)
          have yi := hy i
          have yj := hy j
          have li := hylb i
          have lj := hylb j
          generalize p + lam * (1 / P.bHat i) - lam * m i = Yi at *
          generalize p + lam * (1 / P.bHat j) - lam * m j = Yj at *
          generalize 1 / P.bHat i = ti at *
          generalize 1 / P.bHat j = tj at *
          have h1 : 0 < lam * ti := mul_pos hlam0 hti
          have h0 : ti ^ 2 ≤ tj ^ 2 := pow_le_pow_left₀ hti.le ht 2
          have h2 : Yi ^ 2 ≤ Yj ^ 2 := by
            rw [yi, yj]; nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg lam)]
          exact (pow_le_pow_iff_left₀ (by linarith) (by nlinarith) two_ne_zero).1 h2
        refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
        · have ht := hbinv i j hij
          have hti := one_div_pos.2 (hb i)
          have yi := hy i
          have yj := hy j
          have li := hylb i
          have lj := hylb j
          have hle := hYle i j hij
          have hmj : m j = (p + lam * (1 / P.bHat j) - (p + lam * (1 / P.bHat j) - lam * m j)) / lam := by
            field_simp; ring
          have hmi : m i = (p + lam * (1 / P.bHat i) - (p + lam * (1 / P.bHat i) - lam * m i)) / lam := by
            field_simp; ring
          rw [hmi, hmj]
          apply div_le_div_of_nonneg_right _ hlam0.le
          generalize p + lam * (1 / P.bHat i) - lam * m i = Yi at *
          generalize p + lam * (1 / P.bHat j) - lam * m j = Yj at *
          generalize 1 / P.bHat i = ti at *
          generalize 1 / P.bHat j = tj at *
          have h1 : 0 < lam * ti := mul_pos hlam0 hti
          have hsq : (Yj - Yi) * (Yj + Yi) = lam * (tj - ti) * (lam * (tj + ti)) := by
            linear_combination yj - yi
          have h3 : (Yj - Yi) * (Yj + Yi) ≤ lam * (tj - ti) * (Yj + Yi) := by
            rw [hsq]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlam0.le (by linarith))
            linarith
          have h4 : Yj - Yi ≤ lam * (tj - ti) := le_of_mul_le_mul_right h3 (by linarith)
          linarith
        · have hle := hYle i j hij
          simp only [AsymParams.adjMarkup]
          have : lam * (m j - 1 / P.bHat j) ≤ lam * (m i - 1 / P.bHat i) := by nlinarith
          exact le_of_mul_le_mul_left this hlam0
      · have hmle : ∀ i, m i ≤ 0 := fun i => by
          have := hA1 i; rw [← hπ] at this; nlinarith
        have hz : ∀ i, m i = 0 := by
          have hsum : ∑ i, m i * P.share m i = 0 := hπ.symm
          rw [Finset.sum_eq_zero_iff_of_nonpos] at hsum
          · intro i
            rcases mul_eq_zero.1 (hsum i (Finset.mem_univ _)) with h | h
            · exact h
            · exact absurd h (hqpos i).ne'
          · intro i _; exact mul_nonpos_of_nonpos_of_nonneg (hmle i) (hqpos i).le
        refine ⟨fun i j _ => by rw [hz i, hz j], fun i j hij => ?_⟩
        simp only [AsymParams.adjMarkup, hz]
        linarith [hbinv i j hij]
