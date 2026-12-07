-- Prove2me | solution 1 for ProcessingNetworks.EntropyIneq.Supplement.lemma_D_23
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:15:47.891628+00:00
-- url     : https://prove2.me/submissions/9b8d4796-17ef-45c3-9e74-55d8f0f72457

import Mathlib
import Definitions.hex_41.hex_ff.Def_ProcessingNetworks_EntropyIneq_Supplement_RegularCTMC

open ProcessingNetworks
open ProcessingNetworks.EntropyIneq
open ProcessingNetworks.EntropyIneq.Supplement

open MatrixAnalytic.ProductForm
open scoped NNReal

/-- **Lemma D.23.** For the transition semigroup of a regular CTMC, every transition coordinate
has the explicit uniform-continuity modulus determined by the exit rate of its starting state:
`|Pᵢⱼ(t+h) - Pᵢⱼ(t)| ≤ 1 - exp(-λ(i)h)`.

Dai & Harrison, *Processing Networks* (pre-publication draft 2020-4-2, spnbook.org),
Lemma D.23, p.295 (PDF 311).

**Formalization Note** Both times range over `ℝ≥0`, so the book's conditions `t,h ≥ 0` are in the
types. PMF coordinates are converted to real numbers without loss because they are at most one.
The rate is the starting-state rate `λ(i) = -Λᵢᵢ`, not a global bound. -/
theorem solution {S : Type*} [Countable S] [DecidableEq S]
    (M : RegularCTMC S) (i j : S) (t h : ℝ≥0) :
    |(M.transition (t + h) i j).toReal - (M.transition t i j).toReal| ≤
      1 - Real.exp (-(holdRate M.generator i) * (h : ℝ)) := by
        classical
        have hne_top : ∀ s k l, M.transition s k l ≠ ⊤ := fun s k l => PMF.apply_ne_top _ _
        have hle1 : ∀ s k l, (M.transition s k l).toReal ≤ 1 := by
          intro s k l
          have := PMF.coe_le_one (M.transition s k) l
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
        have hsum : ∀ s k, Summable (fun l => (M.transition s k l).toReal) := fun s k =>
          ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
        have htsum : ∀ s k, ∑' l, (M.transition s k l).toReal = 1 := by
          intro s k; rw [← ENNReal.tsum_toReal_eq (fun l => hne_top s k l), PMF.tsum_coe]; simp
        have hbind : ∀ s u k l, (M.transition (s+u) k l).toReal
            = ∑' m, (M.transition s k m).toReal * (M.transition u m l).toReal := by
          intro s u k l
          rw [M.transition_add, PMF.bind_apply, ENNReal.tsum_toReal_eq]
          · simp [ENNReal.toReal_mul]
          · intro m; exact ENNReal.mul_ne_top (hne_top _ _ _) (hne_top _ _ _)
        have hsum2 : ∀ s u k l, Summable
            (fun m => (M.transition s k m).toReal * (M.transition u m l).toReal) := by
          intro s u k l
          refine Summable.of_nonneg_of_le
            (fun m => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun m => ?_) (hsum s k)
          calc _ ≤ (M.transition s k m).toReal * 1 :=
                mul_le_mul_of_nonneg_left (hle1 u m l) ENNReal.toReal_nonneg
            _ = _ := mul_one _
        let p : ℝ≥0 → ℝ := fun s => (M.transition s i i).toReal
        have hp0 : ∀ s, 0 ≤ p s := fun s => ENNReal.toReal_nonneg
        have hpzero : p 0 = 1 := by simp [p, M.transition_zero]
        have hsuper : ∀ s u, p s * p u ≤ p (s + u) := by
          intro s u
          show _ ≤ (M.transition (s+u) i i).toReal
          rw [hbind, (hsum2 s u i i).tsum_eq_add_tsum_ite i]
          have : 0 ≤ ∑' m, (if m = i then 0 else
              (M.transition s i m).toReal * (M.transition u m i).toReal) :=
            tsum_nonneg (fun m => by split_ifs <;> positivity)
          simp only [p]; linarith
        have hpow : ∀ (n : ℕ) (s : ℝ≥0), p s ^ n ≤ p (n * s) := by
          intro n s
          induction n with
          | zero => simp [hpzero]
          | succ n ih =>
            calc p s ^ (n+1) = p s ^ n * p s := pow_succ _ _
              _ ≤ p (n*s) * p s := mul_le_mul_of_nonneg_right ih (hp0 s)
              _ ≤ p (n*s + s) := hsuper _ _
              _ = p ((n+1:ℕ) * s) := by congr 1; push_cast; ring
        set lam := holdRate M.generator i with hlam
        have hslope : Filter.Tendsto (fun x : ℝ => ((M.transition x.toNNReal i i).toReal - 1) / x)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (-lam)) := by
          have hderiv := M.transition_generator i i
          rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hderiv
          have e : -lam = M.generator i i := by simp [hlam, holdRate]
          rw [e]
          refine hderiv.congr' ?_
          filter_upwards with x
          simp [slope_def_field, M.transition_zero]
        have hlow : ∀ s : ℝ≥0, Real.exp (-lam * s) ≤ p s := by
          intro s
          rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ s from zero_le) with hs | hs
          · subst hs; simp [hpzero]
          have hsr : (0:ℝ) < s := hs
          have hc : ∀ c : ℝ, lam < c → Real.exp (-c * s) ≤ p s := by
            intro c hc
            have hx : Filter.Tendsto (fun n : ℕ => (s:ℝ) / n) Filter.atTop
                (nhdsWithin 0 (Set.Ioi 0)) := by
              refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
              filter_upwards [Filter.eventually_gt_atTop 0] with n hn
              exact div_pos hsr (by exact_mod_cast hn)
            have h1 := (hslope.comp hx).eventually (lt_mem_nhds (show -c < -lam by linarith))
            have h2 : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ 1 + (-c * s) / n := by
              have := (tendsto_const_div_atTop_nhds_zero_nat (-c * (s:ℝ))).const_add 1
              rw [add_zero] at this
              have := this.eventually (Ici_mem_nhds zero_lt_one)
              simpa using this
            refine le_of_tendsto (Real.tendsto_one_add_div_pow_exp (-c * s)) ?_
            filter_upwards [h1, h2, Filter.eventually_gt_atTop 0] with n hn1 hn2 hn
            have hnr : (0:ℝ) < n := by exact_mod_cast hn
            simp only [Function.comp] at hn1
            have hq : 1 + (-c * s) / n ≤ p ((s:ℝ)/n).toNNReal := by
              rw [lt_div_iff₀ (div_pos hsr hnr)] at hn1
              have : (-c * s)/n = -c * (s / n) := by ring
              show _ ≤ (M.transition ((s:ℝ)/n).toNNReal i i).toReal
              linarith
            calc (1 + (-c * s) / n)^n ≤ p ((s:ℝ)/n).toNNReal ^ n := pow_le_pow_left₀ hn2 hq n
              _ ≤ p (n * ((s:ℝ)/n).toNNReal) := hpow _ _
              _ = p s := by
                congr 1
                apply NNReal.eq
                push_cast
                rw [Real.coe_toNNReal _ (div_pos hsr hnr).le]
                field_simp
          have hcl : Filter.Tendsto (fun m : ℕ => Real.exp (-(lam + 1/((m:ℝ)+1)) * s))
              Filter.atTop (nhds (Real.exp (-lam * s))) := by
            have := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_add lam)
            rw [add_zero] at this
            exact ((Real.continuous_exp.tendsto _).comp ((this.neg).mul_const (s:ℝ)))
          refine le_of_tendsto' hcl (fun m => hc _ ?_)
          have : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
          linarith
        have hb := hbind h t i j
        rw [add_comm t h, hb, (hsum2 h t i j).tsum_eq_add_tsum_ite i]
        set R := ∑' m, (if m = i then 0 else
          (M.transition h i m).toReal * (M.transition t m j).toReal) with hR
        have hR0 : 0 ≤ R := tsum_nonneg (fun m => by split_ifs <;> positivity)
        have hsi : Summable (fun m => if m = i then (0:ℝ) else (M.transition h i m).toReal) :=
          Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
            (fun m => by split_ifs <;> simp) (hsum h i)
        have hle' : ∀ m, (if m = i then (0:ℝ) else
            (M.transition h i m).toReal * (M.transition t m j).toReal) ≤
            (if m = i then (0:ℝ) else (M.transition h i m).toReal) := by
          intro m
          split_ifs
          · exact le_refl _
          · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hle1 _ _ _)
        have hsi2 : Summable (fun m => if m = i then (0:ℝ) else
            (M.transition h i m).toReal * (M.transition t m j).toReal) :=
          Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) hle' hsi
        have hR1 : R ≤ 1 - p h := by
          have e := (hsum h i).tsum_eq_add_tsum_ite i
          rw [htsum] at e
          have : R ≤ ∑' m, (if m = i then (0:ℝ) else (M.transition h i m).toReal) :=
            Summable.tsum_le_tsum hle' hsi2 hsi
          show R ≤ 1 - (M.transition h i i).toReal
          linarith
        have ha := hlow h
        have hb1 := hle1 t i j
        have hb0 : 0 ≤ (M.transition t i j).toReal := ENNReal.toReal_nonneg
        have hpa : p h ≤ 1 := hle1 h i i
        change |p h * _ + R - _| ≤ _
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hpa) hb0,
          mul_le_mul_of_nonneg_left hb1 (sub_nonneg.2 hpa)]
