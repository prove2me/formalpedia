-- Prove2me | solution 1 for GaoCascadePricing.UCB.theorem_1
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:55:43.970367+00:00
-- url     : https://prove2.me/submissions/3ca3423c-7248-4b94-bfa8-44ebd3f29c44

import Definitions.hex_93.hex_c6.Def_GaoCascadePricing_UCB_Algorithm

open GaoCascadePricing.UCB
open scoped BigOperators

namespace E4b17

theorem sum_weight_one {J K : ℕ} (θ : Cascade J K) (π : Policy J K)
    (hcw : ∀ p, ∑ o, customerWeight θ p o = 1) :
    ∀ n, ∑ h : History J K n, historyWeight θ π h = 1 := by
  intro n
  induction n with
  | zero => simp [historyWeight]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Action J K × Observation J)).sum_comp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [← ih]
    refine Finset.sum_congr rfl fun g _ => ?_
    have key : ∀ x : Action J K × Observation J,
        historyWeight θ π ((Fin.snocEquiv (fun _ : Fin (n+1) => Action J K × Observation J)) (x, g))
          = historyWeight θ π g * (((π n g) x.1).toReal * customerWeight θ x.1 x.2) := by
      intro x
      unfold historyWeight
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      have h1 : ∀ i : Fin n, historyPrefix (fun j => Fin.snoc (α := fun _ => Action J K × Observation J) g x j) i.castSucc = historyPrefix g i := by
        intro i; funext r
        simp only [historyPrefix, Fin.snoc]
        have : r.val < n := lt_trans r.isLt i.isLt
        simp [this]
      have h2 : historyPrefix (fun j => Fin.snoc (α := fun _ => Action J K × Observation J) g x j) (Fin.last n) = g := by
        funext r
        simp [historyPrefix, Fin.snoc]
      rw [h2]; simp only [h1]
    simp_rw [key]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hcw, mul_one]
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ a)]
    have : ∑ a, (π n g) a = 1 := by
      rw [← (π n g).tsum_coe, tsum_fintype]
    rw [this]; simp

def mkt : Market 1 2 where
  products_pos := by norm_num
  prices_pos := by norm_num
  price k := (k.val : ℝ)
  price_nonneg k := by positivity
  price_strictMono := fun a b h => by simpa using h

noncomputable def th : Cascade 1 2 where
  beta _ k := if k = 0 then 0 else 1/2
  alpha _ _ := 1
  gamma _ := 0
  zeta _ := 0

theorem th_valid : th.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [th] <;> split_ifs <;> norm_num

def p0 : Action 1 2 := fun _ => 0

noncomputable def pol : Policy 1 2 := fun n h => by
  classical
  exact if Initialized h then PMF.pure (Classical.choose (Finite.exists_max (objective mkt h)))
    else PMF.pure p0

theorem pol_ucb : IsUCBCascade mkt pol := by
  intro n h hi p hp q
  classical
  simp only [pol, hi, if_true] at hp
  rw [PMF.pure_apply] at hp
  split_ifs at hp with hpe
  · subst hpe; exact Classical.choose_spec (Finite.exists_max (objective mkt h)) q
  · simp at hp

theorem cw_sum (p : Action 1 2) : ∑ o, customerWeight th p o = 1 := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 6)).symm.sum_comp]
  simp [customerWeight, active, localWeight, Fin.sum_univ_six, th]

theorem cw_zero (p : Action 1 2) (o : Observation 1) (hp : p 0 = 0) (ho : clicked (o 0)) :
    customerWeight th p o = 0 := by
  simp only [customerWeight, Fin.prod_univ_one, active]
  simp [localWeight, th, hp]
  rcases ho with h | h | h <;> simp [h]

theorem actions_p0 (T : ℕ) (h : History 1 2 T) (hw : historyWeight th pol h ≠ 0) (i : Fin T) :
    (h i).1 = p0 := by
  classical
  unfold historyWeight at hw
  have hall := Finset.prod_ne_zero_iff.mp hw
  -- prefix is not initialized
  have hni : ¬ Initialized (historyPrefix h i) := by
    rintro ⟨h1, _⟩
    have hnc := (h1 0 0).2
    simp only [nc, count] at hnc
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnc.ne'
    split_ifs at hr with hc
    · have := hall ⟨r.val, lt_trans r.isLt i.isLt⟩ (Finset.mem_univ _)
      apply this
      exact (by rw [cw_zero (h ⟨r.val, lt_trans r.isLt i.isLt⟩).1 (h ⟨r.val, lt_trans r.isLt i.isLt⟩).2 hc.1 hc.2, mul_zero] :
        ((pol r.val (historyPrefix h ⟨r.val, lt_trans r.isLt i.isLt⟩)) (h ⟨r.val, lt_trans r.isLt i.isLt⟩).1).toReal *
          customerWeight th (h ⟨r.val, lt_trans r.isLt i.isLt⟩).1 (h ⟨r.val, lt_trans r.isLt i.isLt⟩).2 = 0)
    · exact hr rfl
  have := hall i (Finset.mem_univ _)
  have hpi : (pol i.val (historyPrefix h i)) (h i).1 ≠ 0 := by
    intro h0; apply this; rw [h0]; simp
  simp only [pol, hni, if_false] at hpi
  rw [PMF.pure_apply] at hpi
  split_ifs at hpi with he
  · exact he
  · exact absurd rfl hpi

theorem rev_p0 : revenue mkt th p0 = 0 := by
  simp [revenue, p0, th]

theorem opt_ge : (1:ℝ)/2 ≤ optimalRevenue mkt th := by
  have : revenue mkt th (fun _ => 1) = 1/2 := by
    have hI : Finset.Iio (0 : Fin 1) = ∅ := by decide
    simp [revenue, th, reach, mkt, hI]
  rw [← this]
  exact le_csSup (Set.finite_range _).bddAbove ⟨_, rfl⟩

theorem regret_eq (T : ℕ) : regret mkt th pol T = T * optimalRevenue mkt th := by
  unfold regret
  have : ∀ h : History 1 2 T, historyWeight th pol h *
      ∑ i, (optimalRevenue mkt th - revenue mkt th (h i).1) =
      historyWeight th pol h * (T * optimalRevenue mkt th) := by
    intro h
    by_cases hw : historyWeight th pol h = 0
    · simp [hw]
    · congr 1
      simp [actions_p0 T h hw, rev_p0]
  simp_rw [this, ← Finset.sum_mul, sum_weight_one th pol cw_sum, one_mul]


theorem coef_le : regretCoefficient th ≤ 2 := by
  have hb : betaUpper th ≤ 1/2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨jk, rfl⟩
    simp only [th]; split_ifs <;> norm_num
  calc regretCoefficient th ≤ (ENNReal.ofReal (1 - betaUpper th))⁻¹ :=
        le_trans (min_le_right _ _) (min_le_left _ _)
    _ ≤ (ENNReal.ofReal (1/2))⁻¹ := by
        apply ENNReal.inv_le_inv.mpr
        apply ENNReal.ofReal_le_ofReal; linarith
    _ = 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

theorem lpEq : largestPrice mkt = 1 := by
  simp [largestPrice, mkt]

end E4b17

open E4b17 in
theorem solution : ¬ (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (J K : ℕ) (M : Market J K) (π : Policy J K), IsUCBCascade M π →
      ∀ (θ : Cascade J K), θ.Valid → ∀ (T : ℕ), 0 < T →
        ENNReal.ofReal (regret M θ π T) ≤
          ENNReal.ofReal (C₁ * largestPrice M * J * K) +
          ENNReal.ofReal C₂ * regretCoefficient θ *
          ENNReal.ofReal (largestPrice M * (J : ℝ) ^ 2 *
            Real.sqrt ((K : ℝ) * T * Real.log T))) := by
  rintro ⟨C₁, C₂, h1, h2, H⟩
  set s : ℕ := ⌈4 * C₁ + 12 * C₂ + 2⌉₊ with hs
  have hsR : 4 * C₁ + 12 * C₂ + 2 ≤ (s : ℝ) := Nat.le_ceil _
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hspos : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  have HT := H 1 2 mkt pol pol_ucb th th_valid (s ^ 3) (pow_pos hspos 3)
  rw [regret_eq, lpEq] at HT
  push_cast at HT
  set S := Real.sqrt (2 * (s : ℝ) ^ 3 * Real.log ((s : ℝ) ^ 3)) with hS
  have hSle : S ≤ 3 * (s : ℝ) ^ 2 := by
    rw [hS, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hl : Real.log ((s : ℝ) ^ 3) ≤ 3 * s := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < s by linarith)
      push_cast; linarith
    have : 2 * (s : ℝ) ^ 3 * Real.log ((s : ℝ) ^ 3) ≤ 2 * (s : ℝ) ^ 3 * (3 * s) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    nlinarith [pow_pos (show (0:ℝ) < s by linarith) 4]
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hR : ENNReal.ofReal (C₁ * 1 * 1 * 2) + ENNReal.ofReal C₂ * regretCoefficient th *
      ENNReal.ofReal (1 * 1 ^ 2 * S) ≤ ENNReal.ofReal (C₁ * 2 + C₂ * 2 * S) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · norm_num
    · calc ENNReal.ofReal C₂ * regretCoefficient th * ENNReal.ofReal (1 * 1 ^ 2 * S)
          ≤ ENNReal.ofReal C₂ * 2 * ENNReal.ofReal (1 * 1 ^ 2 * S) := by gcongr; exact coef_le
        _ = ENNReal.ofReal (C₂ * 2 * S) := by
          rw [one_pow, one_mul, one_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  have HT2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans HT hR)
  have ho := opt_ge
  have hs3 : (s : ℝ) ^ 3 * (1/2) ≤ (s : ℝ) ^ 3 * optimalRevenue mkt th :=
    mul_le_mul_of_nonneg_left ho (by positivity)
  have hs2 : (1:ℝ) ≤ (s:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hSle (le_of_lt h2)]

