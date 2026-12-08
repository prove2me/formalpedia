-- Prove2me | solution 1 for SupplierLearning.reduced_value_concave
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T19:36:54.210192+00:00
-- url     : https://prove2.me/submissions/14a9a874-4468-4aa7-9c36-f87ae1782878

import Definitions.hex_a4.hex_1e.Def_SupplierLearning_Params
import Definitions.hex_db.hex_52.Def_SupplierLearning_Params_Standing
import Definitions.hex_3a.hex_f6.Def_SupplierLearning_Params_SecondOrder
import Definitions.hex_1d.hex_3f.Def_SupplierLearning_Params_reducedValue
import Definitions.hex_8a.hex_d8.Def_SupplierLearning_Params_kinkPoint
import Definitions.hex_4d.hex_b0.Def_SupplierLearning_Params_poolingThreshold
import Definitions.hex_4c.hex_8f.Def_SupplierLearning_Params_capacityDomain

open SupplierLearning

namespace ReducedValueConcaveProof

private lemma one_sub_nu_pos {P : Params} (hP : P.Standing) : 0 < 1 - P.ν := by
  linarith [hP.ν_lt_one]

private lemma one_sub_rho_pos {P : Params} (hP : P.Standing) : 0 < 1 - P.ρ := by
  linarith [hP.ρ_lt_one]

private lemma kappa_pos {P : Params} (hP : P.Standing) : 0 < P.kappa :=
  div_pos hP.ν_pos (one_sub_nu_pos hP)

private lemma deltaC_pos {P : Params} (hP : P.Standing) : 0 < P.deltaC := by
  unfold Params.deltaC; linarith [hP.cost_lt]

private lemma kinkPoint_pos {P : Params} (hP : P.Standing) : 0 < P.kinkPoint :=
  div_pos (deltaC_pos hP) hP.rh_pos

private lemma rh_sub_kappa_deltaR {P : Params} (hP : P.Standing) :
    P.rh - P.kappa * P.deltaR = P.B := by
  unfold Params.kappa Params.deltaR Params.B
  have h1 : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
  field_simp [h1]
  ring

private lemma Bprime_eq {P : Params} (hP : P.Standing) :
    P.Bprime = (P.rh - P.ν * P.rl + (1 - P.ρ) / P.ρ * P.ν * P.rh) / (1 - P.ν) := by
  unfold Params.Bprime Params.kappa
  have h1 : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
  have h2 : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [h1, h2]
  ring

private lemma rho_Bprime_sub {P : Params} (hP : P.Standing) :
    P.ρ * P.Bprime - (1 - P.ρ) * P.kappa * P.rh = P.ρ * P.B := by
  unfold Params.Bprime Params.kappa Params.B
  have h1 : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
  have h2 : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [h1, h2]
  ring

private lemma Bprime_add_kappa_rh {P : Params} (hP : P.Standing) :
    P.Bprime + P.kappa * P.rh = P.B + P.kappa * P.rh / P.ρ := by
  unfold Params.Bprime Params.kappa Params.B
  have h1 : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
  have h2 : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [h1, h2]
  ring

private lemma B_pos_iff {P : Params} (hP : P.Standing) :
    0 < P.B ↔ P.ν * P.rl < P.rh := by
  unfold Params.B
  rw [div_pos_iff_of_pos_right (one_sub_nu_pos hP)]
  constructor <;> intro h <;> linarith

private lemma B_nonpos_iff {P : Params} (hP : P.Standing) :
    P.B ≤ 0 ↔ P.rh ≤ P.ν * P.rl := by
  unfold Params.B
  have h1 : 0 < 1 - P.ν := one_sub_nu_pos hP
  rw [div_nonpos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · intro h; right; exact ⟨by linarith, le_of_lt h1⟩

private lemma kink_le_iff {P : Params} (hP : P.Standing) (q : ℝ) :
    P.ch - P.rh * q ≤ P.cl ↔ P.kinkPoint ≤ q := by
  unfold Params.kinkPoint Params.deltaC
  rw [div_le_iff₀ hP.rh_pos]
  constructor <;> intro h <;> linarith

private lemma poolingThreshold_bounds {P : Params} (hP : P.Standing) (hB : P.ν * P.rl < P.rh) :
    0 < P.poolingThreshold ∧ P.poolingThreshold < P.kinkPoint := by
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hκ : 0 < P.kappa := kappa_pos hP
  have hΔ : 0 < P.deltaC := deltaC_pos hP
  have hsum : 0 < P.Bprime + P.kappa * P.rh := by
    rw [Bprime_add_kappa_rh hP]
    exact add_pos hBp (div_pos (mul_pos hκ hP.rh_pos) hP.ρ_pos)
  unfold Params.poolingThreshold Params.kinkPoint
  constructor
  · exact div_pos (mul_pos hκ hΔ) (mul_pos hP.ρ_pos hsum)
  · rw [div_lt_div_iff₀ (mul_pos hP.ρ_pos hsum) hP.rh_pos, Bprime_add_kappa_rh hP]
    have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
    have hEq : P.deltaC * (P.ρ * (P.B + P.kappa * P.rh / P.ρ)) - P.kappa * P.deltaC * P.rh =
        P.deltaC * P.ρ * P.B := by
      field_simp [hρ]; ring
    have hpos : 0 < P.deltaC * P.ρ * P.B := mul_pos (mul_pos hΔ hP.ρ_pos) hBp
    linarith

private noncomputable def yPool (P : Params) (q : ℝ) : ℝ := P.poolingQuantity q

private noncomputable def ySgl (P : Params) (q : ℝ) : ℝ :=
  (P.a₂ - P.ch + P.rh * q) / 2 - 1 / 2 * P.kappa * P.deltaC - 1 / 2 * P.kappa * q * P.deltaR

private noncomputable def zSgl (P : Params) : ℝ :=
  (P.a₂ - P.ch) / 2 - 1 / 2 * P.kappa * P.deltaC

private noncomputable def yDbl (P : Params) (q : ℝ) : ℝ :=
  (P.a₂ - P.ch + P.rh * q) / 2 + 1 / 2 * P.kappa * ((P.rh - P.ρ * P.rl) / P.ρ) * q -
    1 / 2 * P.kappa * (1 / P.ρ) * P.deltaC

private noncomputable def zDbl (P : Params) (q : ℝ) : ℝ :=
  (P.a₂ - P.ch) / 2 - 1 / 2 * P.kappa * P.rh * q

private noncomputable def FPool (P : Params) (q : ℝ) : ℝ :=
  (P.a₁ - P.ch - P.kappa * P.deltaC) * q - q ^ 2 + P.δ * (yPool P q) ^ 2

private noncomputable def FSgl (P : Params) (q : ℝ) : ℝ :=
  (P.a₁ - P.ch - P.kappa * P.deltaC) * q - q ^ 2 +
    P.δ * P.ρ * (ySgl P q) ^ 2 + P.δ * (1 - P.ρ) * (zSgl P) ^ 2

private noncomputable def FDbl (P : Params) (q : ℝ) : ℝ :=
  (P.a₁ - P.ch - P.kappa * P.deltaC) * q - q ^ 2 +
    P.δ * P.ρ * (yDbl P q) ^ 2 + P.δ * (1 - P.ρ) * (zDbl P q) ^ 2

private lemma yPool_eq (P : Params) (hP : P.Standing) (q : ℝ) :
    yPool P q = (P.a₂ - P.ch - P.kappa * P.deltaC) / 2 + (P.ρ * P.B / 2) * q := by
  unfold yPool Params.poolingQuantity
  rw [← rh_sub_kappa_deltaR hP]
  ring

private lemma ySgl_eq (P : Params) (hP : P.Standing) (q : ℝ) :
    ySgl P q = zSgl P + (P.B / 2) * q := by
  unfold ySgl zSgl
  rw [← rh_sub_kappa_deltaR hP]
  ring

private lemma yDbl_eq (P : Params) (q : ℝ) :
    yDbl P q = (P.a₂ - P.ch - P.kappa * P.deltaC / P.ρ) / 2 + (P.Bprime / 2) * q := by
  unfold yDbl Params.Bprime
  ring

private lemma yDbl_sub_zDbl (P : Params) (hP : P.Standing) (q : ℝ) :
    yDbl P q - zDbl P q =
      (P.ρ * (P.Bprime + P.kappa * P.rh) * q - P.kappa * P.deltaC) / (2 * P.ρ) := by
  unfold yDbl zDbl Params.Bprime
  have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [hρ]
  ring

private lemma yPool_eq_convex_dbl (P : Params) (hP : P.Standing) (q : ℝ) :
    yPool P q = P.ρ * yDbl P q + (1 - P.ρ) * zDbl P q := by
  rw [yPool_eq P hP, yDbl_eq]
  unfold zDbl
  have h := rho_Bprime_sub hP
  have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [hρ]
  linear_combination -q * h

private lemma reducedObjective_pool (P : Params) (hP : P.Standing) (q : ℝ) :
    P.reducedObjective q (yPool P q) (yPool P q) = FPool P q := by
  unfold Params.reducedObjective Params.typeSurplus Params.rentBound Params.rentFloor
    Params.cost Params.rate FPool
  dsimp only
  have hmax : max (0 : ℝ) ((P.deltaC - P.rh * q) * (yPool P q - yPool P q)) = 0 := by simp
  rw [hmax]
  have h1 := yPool_eq P hP q
  have h2 := rh_sub_kappa_deltaR hP
  linear_combination -2 * P.δ * yPool P q * h1 + P.δ * P.ρ * q * yPool P q * h2

private lemma reducedObjective_sgl (P : Params) (hP : P.Standing) {q : ℝ}
    (hk : P.kinkPoint ≤ q) (hzy : zSgl P ≤ ySgl P q) :
    P.reducedObjective q (ySgl P q) (zSgl P) = FSgl P q := by
  unfold Params.reducedObjective Params.typeSurplus Params.rentBound Params.rentFloor
    Params.cost Params.rate FSgl
  dsimp only
  have hle : P.deltaC - P.rh * q ≤ 0 := by
    have := (kink_le_iff hP q).2 hk
    unfold Params.deltaC; linarith
  have hmax : max (0 : ℝ) ((P.deltaC - P.rh * q) * (ySgl P q - zSgl P)) = 0 :=
    max_eq_left (mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.2 hzy))
  rw [hmax]
  have hy := ySgl_eq P hP q
  have hB := rh_sub_kappa_deltaR hP
  unfold zSgl at hy ⊢
  linear_combination -2 * P.δ * P.ρ * ySgl P q * hy + P.δ * P.ρ * q * ySgl P q * hB

private lemma reducedObjective_dbl (P : Params) (hP : P.Standing) {q : ℝ}
    (hk : q ≤ P.kinkPoint) (hzy : zDbl P q ≤ yDbl P q) :
    P.reducedObjective q (yDbl P q) (zDbl P q) = FDbl P q := by
  unfold Params.reducedObjective Params.typeSurplus Params.rentBound Params.rentFloor
    Params.cost Params.rate FDbl
  dsimp only
  have hge : 0 ≤ P.deltaC - P.rh * q := by
    unfold Params.kinkPoint at hk
    have := (le_div_iff₀ hP.rh_pos).1 hk
    linarith
  have hmax : max (0 : ℝ) ((P.deltaC - P.rh * q) * (yDbl P q - zDbl P q)) =
      (P.deltaC - P.rh * q) * (yDbl P q - zDbl P q) :=
    max_eq_right (mul_nonneg hge (sub_nonneg.2 hzy))
  rw [hmax]
  have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  have hy := yDbl_eq P q
  have hrel := rho_Bprime_sub hP
  have hB := rh_sub_kappa_deltaR hP
  have hkey : P.ρ * (P.a₂ - P.ch + P.rh * q - P.kappa * (P.deltaC + P.deltaR * q)) -
      P.kappa * (1 - P.ρ) * (P.deltaC - P.rh * q) = 2 * P.ρ * yDbl P q := by
    rw [hy]
    field_simp [hρ]
    linear_combination q * P.ρ * hB - q * hrel
  unfold zDbl
  linear_combination P.δ * yDbl P q * hkey

private lemma reducedValue_eq_FPool_of_le (P : Params) (hP : P.Standing)
    (hB : P.rh ≤ P.ν * P.rl) {q : ℝ} (hq : 0 ≤ q) :
    P.reducedValue q = FPool P q := by
  have hB' : P.B ≤ 0 := (B_nonpos_iff hP).2 hB
  unfold Params.reducedValue Params.periodTwoHigh Params.periodTwoLow
  have hnot : ¬ (P.separatingLow q < P.separatingHigh q) := by
    rw [not_lt]
    unfold Params.separatingHigh Params.separatingLow
    by_cases hk : P.ch - P.rh * q ≤ P.cl
    · simp only [if_pos hk]
      have hdiff : ySgl P q - zSgl P = (P.B / 2) * q := by rw [ySgl_eq P hP]; ring
      unfold ySgl zSgl at hdiff
      nlinarith
    · simp only [if_neg hk]
      have hdiff := yDbl_sub_zDbl P hP q
      rw [Bprime_add_kappa_rh hP] at hdiff
      have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
      have hnum : P.ρ * (P.B + P.kappa * P.rh / P.ρ) * q - P.kappa * P.deltaC =
          P.ρ * P.B * q - P.kappa * (P.deltaC - P.rh * q) := by
        field_simp [hρ]; ring
      rw [hnum] at hdiff
      have h1 : P.ρ * P.B * q ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hP.ρ_pos) hB') hq
      have h2 : 0 < P.deltaC - P.rh * q := by unfold Params.deltaC; linarith
      have h3 : 0 < P.kappa * (P.deltaC - P.rh * q) := mul_pos (kappa_pos hP) h2
      have h4 : yDbl P q - zDbl P q ≤ 0 := by
        rw [hdiff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hP.ρ_pos])
      unfold yDbl zDbl at h4
      linarith
  simp only [if_neg hnot]
  exact reducedObjective_pool P hP q

private lemma reducedValue_eq_FPool_of_sep (P : Params) (hP : P.Standing)
    (hB : P.ν * P.rl < P.rh) {q : ℝ} (hq : q ≤ P.poolingThreshold) :
    P.reducedValue q = FPool P q := by
  have ⟨_, hpk⟩ := poolingThreshold_bounds hP hB
  have hlt : q < P.kinkPoint := lt_of_le_of_lt hq hpk
  have hnk : ¬ (P.ch - P.rh * q ≤ P.cl) := by
    rw [kink_le_iff hP]; exact not_le.2 hlt
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hsum : 0 < P.Bprime + P.kappa * P.rh := by
    rw [Bprime_add_kappa_rh hP]
    exact add_pos hBp (div_pos (mul_pos (kappa_pos hP) hP.rh_pos) hP.ρ_pos)
  unfold Params.reducedValue Params.periodTwoHigh Params.periodTwoLow
  have hnot : ¬ (P.separatingLow q < P.separatingHigh q) := by
    rw [not_lt]
    unfold Params.separatingHigh Params.separatingLow
    simp only [if_neg hnk]
    have hdiff := yDbl_sub_zDbl P hP q
    unfold Params.poolingThreshold at hq
    have hmul0 := (le_div_iff₀ (mul_pos hP.ρ_pos hsum)).1 hq
    have hmul : P.ρ * (P.Bprime + P.kappa * P.rh) * q ≤ P.kappa * P.deltaC := by linarith
    have h4 : yDbl P q - zDbl P q ≤ 0 := by
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hP.ρ_pos])
    unfold yDbl zDbl at h4
    linarith
  simp only [if_neg hnot]
  exact reducedObjective_pool P hP q

private lemma yDbl_eq_zDbl_at_qp (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh) :
    yDbl P P.poolingThreshold = zDbl P P.poolingThreshold := by
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hsum : 0 < P.Bprime + P.kappa * P.rh := by
    rw [Bprime_add_kappa_rh hP]
    exact add_pos hBp (div_pos (mul_pos (kappa_pos hP) hP.rh_pos) hP.ρ_pos)
  have hdiff := yDbl_sub_zDbl P hP P.poolingThreshold
  unfold Params.poolingThreshold at hdiff ⊢
  have hne : P.ρ * (P.Bprime + P.kappa * P.rh) ≠ 0 := ne_of_gt (mul_pos hP.ρ_pos hsum)
  have hnum : P.ρ * (P.Bprime + P.kappa * P.rh) *
      (P.kappa * P.deltaC / (P.ρ * (P.Bprime + P.kappa * P.rh))) - P.kappa * P.deltaC = 0 := by
    rw [mul_div_cancel₀ _ hne]; ring
  rw [hnum, zero_div] at hdiff
  linarith

private lemma reducedValue_eq_FDbl_of_sep (P : Params) (hP : P.Standing)
    (hB : P.ν * P.rl < P.rh) {q : ℝ} (h1 : P.poolingThreshold ≤ q) (h2 : q ≤ P.kinkPoint) :
    P.reducedValue q = FDbl P q := by
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hsum : 0 < P.Bprime + P.kappa * P.rh := by
    rw [Bprime_add_kappa_rh hP]
    exact add_pos hBp (div_pos (mul_pos (kappa_pos hP) hP.rh_pos) hP.ρ_pos)
  have hzy : zDbl P q ≤ yDbl P q := by
    have hdiff := yDbl_sub_zDbl P hP q
    unfold Params.poolingThreshold at h1
    have hmul0 := (div_le_iff₀ (mul_pos hP.ρ_pos hsum)).1 h1
    have hmul : P.kappa * P.deltaC ≤ P.ρ * (P.Bprime + P.kappa * P.rh) * q := by linarith
    have h4 : 0 ≤ yDbl P q - zDbl P q := by
      rw [hdiff]
      exact div_nonneg (by linarith) (by linarith [hP.ρ_pos])
    linarith
  rcases eq_or_lt_of_le h1 with rfl | h1lt
  · rw [reducedValue_eq_FPool_of_sep P hP hB le_rfl]
    have heq := yDbl_eq_zDbl_at_qp P hP hB
    have hyp : yPool P P.poolingThreshold = zDbl P P.poolingThreshold := by
      rw [yPool_eq_convex_dbl P hP, heq]; ring
    unfold FPool FDbl
    rw [heq, hyp]
    ring
  · rcases eq_or_lt_of_le h2 with rfl | h2lt
    · have hyk : ySgl P P.kinkPoint = yDbl P P.kinkPoint := by
        unfold ySgl yDbl Params.kinkPoint Params.deltaR
        have hrh : P.rh ≠ 0 := ne_of_gt hP.rh_pos
        have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
        field_simp [hrh, hρ]; ring
      have hzk : zSgl P = zDbl P P.kinkPoint := by
        unfold zSgl zDbl Params.kinkPoint
        have hrh : P.rh ≠ 0 := ne_of_gt hP.rh_pos
        field_simp [hrh]
      have hk_le : P.ch - P.rh * P.kinkPoint ≤ P.cl := (kink_le_iff hP _).2 le_rfl
      have hlt_sgl : zSgl P < ySgl P P.kinkPoint := by
        rw [ySgl_eq P hP]
        have := mul_pos (div_pos hBp two_pos) (kinkPoint_pos hP)
        linarith
      unfold Params.reducedValue Params.periodTwoHigh Params.periodTwoLow
      have hsep : P.separatingLow P.kinkPoint < P.separatingHigh P.kinkPoint := by
        unfold Params.separatingHigh Params.separatingLow
        simp only [if_pos hk_le]; exact hlt_sgl
      simp only [if_pos hsep]
      unfold Params.separatingHigh Params.separatingLow
      simp only [if_pos hk_le]
      change P.reducedObjective P.kinkPoint (ySgl P P.kinkPoint) (zSgl P) = FDbl P P.kinkPoint
      rw [hyk, hzk]
      exact reducedObjective_dbl P hP le_rfl hzy
    · have hnk : ¬ (P.ch - P.rh * q ≤ P.cl) := by
        rw [kink_le_iff hP]; exact not_le.2 h2lt
      have hlt_dbl : zDbl P q < yDbl P q := by
        have hdiff := yDbl_sub_zDbl P hP q
        unfold Params.poolingThreshold at h1lt
        have hmul0 := (div_lt_iff₀ (mul_pos hP.ρ_pos hsum)).1 h1lt
        have hmul : P.kappa * P.deltaC < P.ρ * (P.Bprime + P.kappa * P.rh) * q := by linarith
        have h4 : 0 < yDbl P q - zDbl P q := by
          rw [hdiff]
          exact div_pos (by linarith) (by linarith [hP.ρ_pos])
        linarith
      unfold Params.reducedValue Params.periodTwoHigh Params.periodTwoLow
      have hsep : P.separatingLow q < P.separatingHigh q := by
        unfold Params.separatingHigh Params.separatingLow
        simp only [if_neg hnk]; exact hlt_dbl
      simp only [if_pos hsep]
      unfold Params.separatingHigh Params.separatingLow
      simp only [if_neg hnk]
      exact reducedObjective_dbl P hP h2 hzy

private lemma reducedValue_eq_FSgl_of_sep (P : Params) (hP : P.Standing)
    (hB : P.ν * P.rl < P.rh) {q : ℝ} (hk : P.kinkPoint ≤ q) :
    P.reducedValue q = FSgl P q := by
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hqpos : 0 < q := lt_of_lt_of_le (kinkPoint_pos hP) hk
  have hk_le : P.ch - P.rh * q ≤ P.cl := (kink_le_iff hP q).2 hk
  have hlt_sgl : zSgl P < ySgl P q := by
    rw [ySgl_eq P hP]
    have := mul_pos (div_pos hBp two_pos) hqpos
    linarith
  unfold Params.reducedValue Params.periodTwoHigh Params.periodTwoLow
  have hsep : P.separatingLow q < P.separatingHigh q := by
    unfold Params.separatingHigh Params.separatingLow
    simp only [if_pos hk_le]; exact hlt_sgl
  simp only [if_pos hsep]
  unfold Params.separatingHigh Params.separatingLow
  simp only [if_pos hk_le]
  exact reducedObjective_sgl P hP hk (le_of_lt hlt_sgl)

private noncomputable def aPool (P : Params) : ℝ := -1 + P.δ * (P.ρ * P.B) ^ 2 / 4
private noncomputable def bPool (P : Params) : ℝ :=
  P.a₁ - P.ch - P.kappa * P.deltaC + P.δ * P.ρ * P.B * ((P.a₂ - P.ch - P.kappa * P.deltaC) / 2)
private noncomputable def cPool (P : Params) : ℝ :=
  P.δ * ((P.a₂ - P.ch - P.kappa * P.deltaC) / 2) ^ 2

private noncomputable def aSgl (P : Params) : ℝ := -1 + P.δ * P.ρ * P.B ^ 2 / 4
private noncomputable def bSgl (P : Params) : ℝ :=
  P.a₁ - P.ch - P.kappa * P.deltaC + P.δ * P.ρ * P.B * zSgl P
private noncomputable def cSgl (P : Params) : ℝ := P.δ * (zSgl P) ^ 2

private noncomputable def aDbl (P : Params) : ℝ :=
  -1 + P.δ * P.ρ * P.Bprime ^ 2 / 4 + P.δ * (1 - P.ρ) * (P.kappa * P.rh) ^ 2 / 4
private noncomputable def bDbl (P : Params) : ℝ :=
  P.a₁ - P.ch - P.kappa * P.deltaC +
    P.δ * P.ρ * P.Bprime * ((P.a₂ - P.ch - P.kappa * P.deltaC / P.ρ) / 2) -
    P.δ * (1 - P.ρ) * P.kappa * P.rh * ((P.a₂ - P.ch) / 2)
private noncomputable def cDbl (P : Params) : ℝ :=
  P.δ * P.ρ * ((P.a₂ - P.ch - P.kappa * P.deltaC / P.ρ) / 2) ^ 2 +
    P.δ * (1 - P.ρ) * ((P.a₂ - P.ch) / 2) ^ 2

private lemma FPool_quad (P : Params) (hP : P.Standing) (q : ℝ) :
    FPool P q = aPool P * q ^ 2 + bPool P * q + cPool P := by
  unfold FPool aPool bPool cPool
  rw [yPool_eq P hP]; ring

private lemma FSgl_quad (P : Params) (hP : P.Standing) (q : ℝ) :
    FSgl P q = aSgl P * q ^ 2 + bSgl P * q + cSgl P := by
  unfold FSgl aSgl bSgl cSgl
  rw [ySgl_eq P hP]; ring

private lemma FDbl_quad (P : Params) (q : ℝ) :
    FDbl P q = aDbl P * q ^ 2 + bDbl P * q + cDbl P := by
  unfold FDbl aDbl bDbl cDbl zDbl
  rw [yDbl_eq]; ring

private lemma aDbl_neg (P : Params) (hP : P.Standing) (hA3 : P.ConditionA3) : aDbl P < 0 := by
  unfold aDbl
  unfold Params.ConditionA3 at hA3
  have h1 : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
  have hBp := Bprime_eq hP
  have hκ : P.kappa = P.ν / (1 - P.ν) := rfl
  have heq : 2 * (P.δ * P.ρ * P.Bprime ^ 2 / 4 + P.δ * (1 - P.ρ) * (P.kappa * P.rh) ^ 2 / 4) =
      P.δ * P.ρ / (2 * (1 - P.ν) ^ 2) *
        (P.rh - P.ν * P.rl + (1 - P.ρ) / P.ρ * P.ν * P.rh) ^ 2 +
      P.ν ^ 2 * P.δ * (1 - P.ρ) * P.rh ^ 2 / (2 * (1 - P.ν) ^ 2) := by
    rw [hBp, hκ]
    field_simp [h1]
    ring
  linarith

private lemma aSgl_neg (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh)
    (hA3 : P.ConditionA3) : aSgl P < 0 := by
  have hDbl := aDbl_neg P hP hA3
  unfold aSgl aDbl at *
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hdiff : P.Bprime - P.B = (1 - P.ρ) * P.kappa * P.rh / P.ρ := by
    have h := rho_Bprime_sub hP
    have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
    field_simp [hρ]
    linarith
  have hB_lt : P.B < P.Bprime := by
    have hpos : 0 < (1 - P.ρ) * P.kappa * P.rh / P.ρ :=
      div_pos (mul_pos (mul_pos (one_sub_rho_pos hP) (kappa_pos hP)) hP.rh_pos) hP.ρ_pos
    linarith
  have hsq : P.B ^ 2 < P.Bprime ^ 2 := by nlinarith
  have hterm1 : P.δ * P.ρ * P.B ^ 2 / 4 < P.δ * P.ρ * P.Bprime ^ 2 / 4 := by
    have hdp : 0 < P.δ * P.ρ := mul_pos hP.δ_pos hP.ρ_pos
    nlinarith
  have hterm2 : 0 ≤ P.δ * (1 - P.ρ) * (P.kappa * P.rh) ^ 2 / 4 :=
    div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos) (le_of_lt (one_sub_rho_pos hP)))
      (sq_nonneg _)) (by norm_num)
  linarith

private lemma aPool_neg_of_sep (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh)
    (hA3 : P.ConditionA3) : aPool P < 0 := by
  have hSgl := aSgl_neg P hP hB hA3
  unfold aPool aSgl at *
  have h1 : (P.ρ * P.B) ^ 2 ≤ P.ρ * P.B ^ 2 := by
    have hρ0 : 0 ≤ P.ρ := le_of_lt hP.ρ_pos
    have h1ρ : 0 ≤ 1 - P.ρ := le_of_lt (one_sub_rho_pos hP)
    have hB2 : 0 ≤ P.B ^ 2 := sq_nonneg P.B
    have hprod : 0 ≤ P.ρ * (1 - P.ρ) * P.B ^ 2 := mul_nonneg (mul_nonneg hρ0 h1ρ) hB2
    linarith [show P.ρ * P.B ^ 2 - (P.ρ * P.B) ^ 2 = P.ρ * (1 - P.ρ) * P.B ^ 2 by ring]
  have hδ : 0 < P.δ := hP.δ_pos
  nlinarith

private lemma aPool_neg_of_le (P : Params) (hSO : P.SecondOrder) (hB : P.rh ≤ P.ν * P.rl) :
    aPool P < 0 := by
  unfold aPool
  have h := hSO.pooling hB
  nlinarith

private lemma deriv_FPool_eq (P : Params) (hP : P.Standing) (q : ℝ) :
    2 * aPool P * q + bPool P = P.a₁ - P.ch - P.kappa * P.deltaC - 2 * q +
      P.δ * P.ρ * P.B * yPool P q := by
  unfold aPool bPool
  rw [yPool_eq P hP]; ring

private lemma deriv_FSgl_eq (P : Params) (hP : P.Standing) (q : ℝ) :
    2 * aSgl P * q + bSgl P = P.a₁ - P.ch - P.kappa * P.deltaC - 2 * q +
      P.δ * P.ρ * P.B * ySgl P q := by
  unfold aSgl bSgl
  rw [ySgl_eq P hP]; ring

private lemma deriv_FDbl_eq (P : Params) (q : ℝ) :
    2 * aDbl P * q + bDbl P = P.a₁ - P.ch - P.kappa * P.deltaC - 2 * q +
      P.δ * P.ρ * P.Bprime * yDbl P q - P.δ * (1 - P.ρ) * P.kappa * P.rh * zDbl P q := by
  unfold aDbl bDbl zDbl
  rw [yDbl_eq]; ring

private lemma deriv_join_qp (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh) :
    2 * aPool P * P.poolingThreshold + bPool P =
      2 * aDbl P * P.poolingThreshold + bDbl P := by
  rw [deriv_FPool_eq P hP, deriv_FDbl_eq]
  have heq := yDbl_eq_zDbl_at_qp P hP hB
  have hyp : yPool P P.poolingThreshold = zDbl P P.poolingThreshold := by
    rw [yPool_eq_convex_dbl P hP, heq]; ring
  rw [heq, hyp]
  have hrel := rho_Bprime_sub hP
  linear_combination -P.δ * zDbl P P.poolingThreshold * hrel

private lemma deriv_join_kink (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh) :
    2 * aSgl P * P.kinkPoint + bSgl P ≤ 2 * aDbl P * P.kinkPoint + bDbl P := by
  rw [deriv_FSgl_eq P hP, deriv_FDbl_eq]
  have hyk : ySgl P P.kinkPoint = yDbl P P.kinkPoint := by
    unfold ySgl yDbl Params.kinkPoint Params.deltaR
    have hrh : P.rh ≠ 0 := ne_of_gt hP.rh_pos
    have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
    field_simp [hrh, hρ]; ring
  have hzk : zSgl P = zDbl P P.kinkPoint := by
    unfold zSgl zDbl Params.kinkPoint
    have hrh : P.rh ≠ 0 := ne_of_gt hP.rh_pos
    field_simp [hrh]
  rw [← hyk, ← hzk]
  have hrel := rho_Bprime_sub hP
  have hdiff : (P.δ * P.ρ * P.Bprime * ySgl P P.kinkPoint -
      P.δ * (1 - P.ρ) * P.kappa * P.rh * zSgl P) -
      P.δ * P.ρ * P.B * ySgl P P.kinkPoint =
      P.δ * (1 - P.ρ) * P.kappa * P.rh * (ySgl P P.kinkPoint - zSgl P) := by
    linear_combination P.δ * ySgl P P.kinkPoint * hrel
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hzy : 0 ≤ ySgl P P.kinkPoint - zSgl P := by
    rw [ySgl_eq P hP]
    have := mul_pos (div_pos hBp two_pos) (kinkPoint_pos hP)
    linarith
  have hpos : 0 ≤ P.δ * (1 - P.ρ) * P.kappa * P.rh * (ySgl P P.kinkPoint - zSgl P) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hP.δ_pos)
      (le_of_lt (one_sub_rho_pos hP))) (le_of_lt (kappa_pos hP))) (le_of_lt hP.rh_pos)) hzy
  linarith

private lemma strictConcaveOn_of_strictSupergrad {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hsg : ∀ m ∈ S, ∃ s : ℝ, ∀ u ∈ S, u ≠ m → f u < f m + s * (u - m)) :
    StrictConcaveOn ℝ S f := by
  refine ⟨hS, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hm : a * x + b * y ∈ S := by
    have := hS hx hy (le_of_lt ha) (le_of_lt hb) hab
    simpa only [smul_eq_mul] using this
  obtain ⟨s, hs⟩ := hsg (a * x + b * y) hm
  have hxm : x ≠ a * x + b * y := by
    intro h
    have hmul : b * (x - y) = 0 := by linear_combination h + x * hab
    exact hxy (sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left (ne_of_gt hb)))
  have hym : y ≠ a * x + b * y := by
    intro h
    have hmul : a * (y - x) = 0 := by linear_combination h + y * hab
    exact hxy (sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left (ne_of_gt ha))).symm
  have h1 := hs x hx hxm
  have h2 := hs y hy hym
  have hmul1 : a * f x < a * (f (a * x + b * y) + s * (x - (a * x + b * y))) :=
    mul_lt_mul_of_pos_left h1 ha
  have hmul2 : b * f y < b * (f (a * x + b * y) + s * (y - (a * x + b * y))) :=
    mul_lt_mul_of_pos_left h2 hb
  have hsum : a * (f (a * x + b * y) + s * (x - (a * x + b * y))) +
      b * (f (a * x + b * y) + s * (y - (a * x + b * y))) = f (a * x + b * y) := by
    linear_combination (f (a * x + b * y) - s * (a * x + b * y)) * hab
  simp only [smul_eq_mul]
  linarith

private lemma quad_sub_lt (a b c u v : ℝ) (ha : a < 0) (huv : u ≠ v) :
    (a * u ^ 2 + b * u + c) - (a * v ^ 2 + b * v + c) < (2 * a * v + b) * (u - v) := by
  have hsq : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 huv)
  have hid : (a * u ^ 2 + b * u + c) - (a * v ^ 2 + b * v + c) - (2 * a * v + b) * (u - v) =
      a * (u - v) ^ 2 := by ring
  nlinarith

private lemma quad_sub_le (a b c u v : ℝ) (ha : a < 0) :
    (a * u ^ 2 + b * u + c) - (a * v ^ 2 + b * v + c) ≤ (2 * a * v + b) * (u - v) := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · exact le_of_lt (quad_sub_lt a b c u v ha huv)

private lemma three_piece_strictSupergrad {f : ℝ → ℝ} {p k : ℝ} (hpk : p < k)
    {a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℝ}
    (ha1 : a1 < 0) (ha2 : a2 < 0) (ha3 : a3 < 0)
    (hf1 : ∀ x, 0 ≤ x → x ≤ p → f x = a1 * x ^ 2 + b1 * x + c1)
    (hf2 : ∀ x, p ≤ x → x ≤ k → f x = a2 * x ^ 2 + b2 * x + c2)
    (hf3 : ∀ x, k ≤ x → f x = a3 * x ^ 2 + b3 * x + c3)
    (hp0 : 0 ≤ p)
    (hd12 : 2 * a2 * p + b2 ≤ 2 * a1 * p + b1)
    (hd23 : 2 * a3 * k + b3 ≤ 2 * a2 * k + b2) :
    ∀ m ∈ Set.Ici (0 : ℝ), ∃ s : ℝ, ∀ u ∈ Set.Ici (0 : ℝ), u ≠ m → f u < f m + s * (u - m) := by
  intro m hm
  have h_le_p_left : ∀ x, 0 ≤ x → x ≤ p → f x - f p ≤ (2 * a1 * p + b1) * (x - p) := by
    intro x hx hxp
    rw [hf1 x hx hxp, hf1 p hp0 le_rfl]
    exact quad_sub_le a1 b1 c1 x p ha1
  have h_p_k_left : ∀ x, p ≤ x → x ≤ k → f x - f k ≤ (2 * a2 * k + b2) * (x - k) := by
    intro x hpx hxk
    rw [hf2 x hpx hxk, hf2 k (le_of_lt hpk) le_rfl]
    exact quad_sub_le a2 b2 c2 x k ha2
  have h_ge_k_right : ∀ x, k ≤ x → f x - f k ≤ (2 * a3 * k + b3) * (x - k) := by
    intro x hkx
    rw [hf3 x hkx, hf3 k le_rfl]
    exact quad_sub_le a3 b3 c3 x k ha3
  by_cases hmp : m ≤ p
  · refine ⟨2 * a1 * m + b1, fun u hu hum => ?_⟩
    by_cases hup : u ≤ p
    · rw [hf1 u hu hup, hf1 m hm hmp]
      linarith [quad_sub_lt a1 b1 c1 u m ha1 hum]
    · push Not at hup
      have h1 : f p - f m ≤ (2 * a1 * m + b1) * (p - m) := by
        rw [hf1 p hp0 le_rfl, hf1 m hm hmp]
        exact quad_sub_le a1 b1 c1 p m ha1
      have hd_m : 2 * a2 * p + b2 ≤ 2 * a1 * m + b1 := by nlinarith
      by_cases huk : u ≤ k
      · have h2 : f u - f p < (2 * a2 * p + b2) * (u - p) := by
          rw [hf2 u (le_of_lt hup) huk, hf2 p le_rfl (le_of_lt hpk)]
          exact quad_sub_lt a2 b2 c2 u p ha2 (ne_of_gt hup)
        nlinarith
      · push Not at huk
        have h2 : f k - f p < (2 * a2 * p + b2) * (k - p) := by
          rw [hf2 k (le_of_lt hpk) le_rfl, hf2 p le_rfl (le_of_lt hpk)]
          exact quad_sub_lt a2 b2 c2 k p ha2 (ne_of_gt hpk)
        have h3 := h_ge_k_right u (le_of_lt huk)
        have hd_k : 2 * a3 * k + b3 ≤ 2 * a1 * m + b1 := by nlinarith
        nlinarith
  · push Not at hmp
    by_cases hmk : m ≤ k
    · refine ⟨2 * a2 * m + b2, fun u hu hum => ?_⟩
      by_cases hup : u ≤ p
      · have h1 := h_le_p_left u hu hup
        have h2 : f p - f m < (2 * a2 * m + b2) * (p - m) := by
          rw [hf2 p le_rfl (le_of_lt hpk), hf2 m (le_of_lt hmp) hmk]
          exact quad_sub_lt a2 b2 c2 p m ha2 (ne_of_lt hmp)
        have hd_m : 2 * a2 * m + b2 ≤ 2 * a1 * p + b1 := by nlinarith
        nlinarith
      · push Not at hup
        by_cases huk : u ≤ k
        · rw [hf2 u (le_of_lt hup) huk, hf2 m (le_of_lt hmp) hmk]
          linarith [quad_sub_lt a2 b2 c2 u m ha2 hum]
        · push Not at huk
          have h1 : f k - f m ≤ (2 * a2 * m + b2) * (k - m) := by
            rw [hf2 k (le_of_lt hpk) le_rfl, hf2 m (le_of_lt hmp) hmk]
            exact quad_sub_le a2 b2 c2 k m ha2
          have h2 : f u - f k < (2 * a3 * k + b3) * (u - k) := by
            rw [hf3 u (le_of_lt huk), hf3 k le_rfl]
            exact quad_sub_lt a3 b3 c3 u k ha3 (ne_of_gt huk)
          have hd_k : 2 * a3 * k + b3 ≤ 2 * a2 * m + b2 := by nlinarith
          nlinarith
    · push Not at hmk
      refine ⟨2 * a3 * m + b3, fun u hu hum => ?_⟩
      by_cases huk : k ≤ u
      · rw [hf3 u huk, hf3 m (le_of_lt hmk)]
        linarith [quad_sub_lt a3 b3 c3 u m ha3 hum]
      · push Not at huk
        have h1 : f k - f m < (2 * a3 * m + b3) * (k - m) := by
          rw [hf3 k le_rfl, hf3 m (le_of_lt hmk)]
          exact quad_sub_lt a3 b3 c3 k m ha3 (ne_of_lt hmk)
        have hd_k : 2 * a3 * m + b3 ≤ 2 * a2 * k + b2 := by nlinarith
        by_cases hup : p ≤ u
        · have h2 := h_p_k_left u hup (le_of_lt huk)
          nlinarith
        · push Not at hup
          have h2 := h_p_k_left p le_rfl (le_of_lt hpk)
          have h3 := h_le_p_left u hu (le_of_lt hup)
          have hd_p : 2 * a3 * m + b3 ≤ 2 * a1 * p + b1 := by nlinarith
          nlinarith

private lemma capacityDomain_convex (P : Params) : Convex ℝ P.capacityDomain := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Params.capacityDomain, smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
  have h1 : a * ((P.rh - P.rl) * x) ≤ a * (P.ch - P.cl) := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 : b * ((P.rh - P.rl) * y) ≤ b * (P.ch - P.cl) := mul_le_mul_of_nonneg_left hy.2 hb
  have h3 : (P.rh - P.rl) * (a * x + b * y) =
      a * ((P.rh - P.rl) * x) + b * ((P.rh - P.rl) * y) := by ring
  have h4 : a * (P.ch - P.cl) + b * (P.ch - P.cl) = P.ch - P.cl := by
    linear_combination (P.ch - P.cl) * hab
  linarith

private lemma capacityDomain_subset_Ici (P : Params) : P.capacityDomain ⊆ Set.Ici (0 : ℝ) :=
  fun _ h => h.1

private lemma continuous_quad (a b c : ℝ) : Continuous (fun q : ℝ => a * q ^ 2 + b * q + c) :=
  ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
    continuous_const

private lemma continuousAt_of_piecewise_quad {f : ℝ → ℝ} {p k : ℝ} (hpk : p < k)
    {a1 b1 c1 a2 b2 c2 : ℝ}
    (hL : ∀ q, p ≤ q → q ≤ k → f q = a1 * q ^ 2 + b1 * q + c1)
    (hR : ∀ q, k ≤ q → f q = a2 * q ^ 2 + b2 * q + c2) :
    ContinuousAt f k := by
  have hleft : ContinuousWithinAt f (Set.Iic k) k := by
    refine (continuous_quad a1 b1 c1).continuousWithinAt.congr_of_eventuallyEq ?_
      (hL k (le_of_lt hpk) le_rfl)
    filter_upwards [Icc_mem_nhdsLE hpk] with q hq
    exact hL q hq.1 hq.2
  have hright : ContinuousWithinAt f (Set.Ici k) k := by
    refine (continuous_quad a2 b2 c2).continuousWithinAt.congr_of_eventuallyEq ?_ (hR k le_rfl)
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hR q hq
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨hleft.mono Set.Iio_subset_Iic_self, hright.mono Set.Ioi_subset_Ici_self⟩

private lemma continuousAt_of_quad_Ici {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    {a b c : ℝ} (h : ∀ q, 0 ≤ q → f q = a * q ^ 2 + b * q + c) :
    ContinuousAt f k := by
  refine (continuous_quad a b c).continuousAt.congr ?_
  filter_upwards [Ici_mem_nhds hk] with q hq
  exact (h q hq).symm

end ReducedValueConcaveProof

open ReducedValueConcaveProof in
theorem solution (P : Params) (hP : P.Standing) (hSO : P.SecondOrder) :
    ContinuousAt P.reducedValue P.kinkPoint ∧
    StrictConcaveOn ℝ P.capacityDomain P.reducedValue ∧
    (P.ν * P.rl < P.rh →
      (∃ a b c : ℝ, a < 0 ∧ ∀ q, 0 ≤ q → q ≤ P.poolingThreshold →
        P.reducedValue q = a * q ^ 2 + b * q + c) ∧
      (∃ a b c : ℝ, a < 0 ∧ ∀ q, P.poolingThreshold ≤ q → q ≤ P.kinkPoint →
        P.reducedValue q = a * q ^ 2 + b * q + c) ∧
      (∃ a b c : ℝ, a < 0 ∧ ∀ q, P.kinkPoint ≤ q →
        P.reducedValue q = a * q ^ 2 + b * q + c)) ∧
    (P.rh ≤ P.ν * P.rl →
      ∃ a b c : ℝ, a < 0 ∧ ∀ q, 0 ≤ q → P.reducedValue q = a * q ^ 2 + b * q + c) := by
  have hPieceSep : P.ν * P.rl < P.rh →
      (∃ a b c : ℝ, a < 0 ∧ ∀ q, 0 ≤ q → q ≤ P.poolingThreshold →
        P.reducedValue q = a * q ^ 2 + b * q + c) ∧
      (∃ a b c : ℝ, a < 0 ∧ ∀ q, P.poolingThreshold ≤ q → q ≤ P.kinkPoint →
        P.reducedValue q = a * q ^ 2 + b * q + c) ∧
      (∃ a b c : ℝ, a < 0 ∧ ∀ q, P.kinkPoint ≤ q →
        P.reducedValue q = a * q ^ 2 + b * q + c) := by
    intro hB
    have hA3 := hSO.separating hB
    refine ⟨⟨aPool P, bPool P, cPool P, aPool_neg_of_sep P hP hB hA3, fun q _ hq => ?_⟩,
      ⟨aDbl P, bDbl P, cDbl P, aDbl_neg P hP hA3, fun q h1 h2 => ?_⟩,
      ⟨aSgl P, bSgl P, cSgl P, aSgl_neg P hP hB hA3, fun q hk => ?_⟩⟩
    · rw [reducedValue_eq_FPool_of_sep P hP hB hq, FPool_quad P hP]
    · rw [reducedValue_eq_FDbl_of_sep P hP hB h1 h2, FDbl_quad]
    · rw [reducedValue_eq_FSgl_of_sep P hP hB hk, FSgl_quad P hP]
  have hPiecePool : P.rh ≤ P.ν * P.rl →
      ∃ a b c : ℝ, a < 0 ∧ ∀ q, 0 ≤ q → P.reducedValue q = a * q ^ 2 + b * q + c := by
    intro hB
    refine ⟨aPool P, bPool P, cPool P, aPool_neg_of_le P hSO hB, fun q hq => ?_⟩
    rw [reducedValue_eq_FPool_of_le P hP hB hq, FPool_quad P hP]
  have hCont : ContinuousAt P.reducedValue P.kinkPoint := by
    by_cases hB : P.ν * P.rl < P.rh
    · have ⟨_, hpk⟩ := poolingThreshold_bounds hP hB
      exact continuousAt_of_piecewise_quad hpk
        (fun q h1 h2 => by rw [reducedValue_eq_FDbl_of_sep P hP hB h1 h2, FDbl_quad])
        (fun q hk => by rw [reducedValue_eq_FSgl_of_sep P hP hB hk, FSgl_quad P hP])
    · push Not at hB
      exact continuousAt_of_quad_Ici (kinkPoint_pos hP)
        (fun q hq => by rw [reducedValue_eq_FPool_of_le P hP hB hq, FPool_quad P hP])
  have hConc : StrictConcaveOn ℝ P.capacityDomain P.reducedValue := by
    have hIci : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) P.reducedValue := by
      apply strictConcaveOn_of_strictSupergrad (convex_Ici 0)
      by_cases hB : P.ν * P.rl < P.rh
      · have hA3 := hSO.separating hB
        have ⟨hp0, hpk⟩ := poolingThreshold_bounds hP hB
        exact three_piece_strictSupergrad hpk
          (aPool_neg_of_sep P hP hB hA3) (aDbl_neg P hP hA3) (aSgl_neg P hP hB hA3)
          (fun q _ hq => by rw [reducedValue_eq_FPool_of_sep P hP hB hq, FPool_quad P hP])
          (fun q h1 h2 => by rw [reducedValue_eq_FDbl_of_sep P hP hB h1 h2, FDbl_quad])
          (fun q hk => by rw [reducedValue_eq_FSgl_of_sep P hP hB hk, FSgl_quad P hP])
          (le_of_lt hp0)
          (le_of_eq (deriv_join_qp P hP hB).symm)
          (deriv_join_kink P hP hB)
      · push Not at hB
        have ha := aPool_neg_of_le P hSO hB
        intro m hm
        refine ⟨2 * aPool P * m + bPool P, fun u hu hum => ?_⟩
        rw [reducedValue_eq_FPool_of_le P hP hB hu, reducedValue_eq_FPool_of_le P hP hB hm,
          FPool_quad P hP, FPool_quad P hP]
        linarith [quad_sub_lt (aPool P) (bPool P) (cPool P) u m ha hum]
    exact ⟨capacityDomain_convex P, fun x hx y hy hxy a b ha hb hab =>
      hIci.2 (capacityDomain_subset_Ici P hx) (capacityDomain_subset_Ici P hy) hxy ha hb hab⟩
  exact ⟨hCont, hConc, hPieceSep, hPiecePool⟩
