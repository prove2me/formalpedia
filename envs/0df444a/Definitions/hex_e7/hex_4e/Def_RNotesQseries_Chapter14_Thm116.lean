-- Prove2me | Definitions.hex_e7.hex_4e.Def_RNotesQseries_Chapter14_Thm116
-- name    : RNotesQseries_Chapter14_Thm116
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:35:27.050934+00:00
-- url     : https://prove2.me/theorems/e74e9494-a2a1-5c5e-9ba6-e2b0d5b10ee4
-- title:
--   q-series library module Chapter14_Thm116 (rnote support copy)
-- statement:
--   Support module `Chapter14_Thm116` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 26 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter14_Thm116 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_6a.hex_2e.Def_RNotesQseries_Pending_RamanujanQuinticJTP
import Definitions.hex_5f.hex_b2.Def_RNotesQseries_Pending_ASD_EtaProducts
import Definitions.hex_b8.hex_9d.Def_RNotesQseries_Chapter11

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 14 — Chan Theorem 11.6 formal target

This file records the formal-power-series objects for the Lost Notebook
identity in Chan Theorem 11.6 and closes the reusable JTP-at-a-fifth-root
denominator collapse.  The remaining unproved bridge is isolated as a single
product identity involving the Rogers-Ramanujan `G,H` product factors below.
-/

namespace RNotesQseries
namespace PartIII
namespace Ch14Thm116

open PowerSeries
open Filter
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.JTPFormalPSPentagonal
open RNotesQseries.Pending.RamanujanQuintic
open RNotesQseries.Pending.RamanujanQuinticJTP
open RNotesQseries.Pending.Ch16MBIProof

noncomputable abbrev CPowerSeries := ℂ⟦X⟧

/-! ## The four product-side series in Theorem 11.6 -/

/-- Formal `f(-q^25) = (q^25;q^25)_∞`. -/
noncomputable def fMinusQ25PS : CPowerSeries :=
  PowerSeries.expand 25 (by decide) (qPochInfPS ℂ)



/-- Denominator of `H(q^5)`: `(q^10,q^15;q^25)_∞`. -/
noncomputable def rrHDenAtQ5PS : CPowerSeries :=
  qPochAPPS ℂ 10 25 * qPochAPPS ℂ 15 25





















/-! ## Period normalizations for a primitive fifth root -/



theorem zeta_inv_eq_pow_four {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    ζ⁻¹ = ζ ^ 4 := by
  apply inv_eq_of_mul_eq_one_right
  calc
    ζ * ζ ^ 4 = ζ ^ 5 := by ring
    _ = 1 := hζ.pow_eq_one









/-! ## Product rewrites for the §8.3 factors -/

theorem fMinusQ25PS_eq_qPochAPPS_25_25 :
    fMinusQ25PS = qPochAPPS ℂ 25 25 := by
  unfold fMinusQ25PS
  rw [qPochInfPS_eq_tprod ℂ]
  rw [(multipliable_one_sub_X_pow_succ ℂ).map_tprod
    (PowerSeries.expand 25 (by decide))
    (RNotesQseries.Pending.ASDEtaProducts.continuous_expand ℂ 25 (by decide))]
  unfold qPochAPPS
  apply tprod_congr
  intro n
  calc
    PowerSeries.expand 25 (by decide) ((1 : ℂ⟦X⟧) - PowerSeries.X ^ (n + 1))
        = (1 : ℂ⟦X⟧) - PowerSeries.X ^ (25 * (n + 1)) := by
          rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    _ = apFactorPS ℂ 25 25 n := by
          rw [apFactorPS]
          congr 1
          ring_nf

theorem section83A_eq_rrHDenAtQ5PS_mul_fMinusQ25PS :
    section83A ℂ = rrHDenAtQ5PS * fMinusQ25PS := by
  calc
    section83A ℂ = RNotesQseries.Pending.ASDEtaProducts.asd5FSeriesPS ℂ := rfl
    _ = RNotesQseries.Pending.ASDEtaProducts.asd5FProductPS ℂ :=
        RNotesQseries.Pending.ASDEtaProducts.asd5FProductPS_eq_asd5FSeriesPS_complex.symm
    _ = rrHDenAtQ5PS * fMinusQ25PS := by
        unfold RNotesQseries.Pending.ASDEtaProducts.asd5FProductPS
          rrHDenAtQ5PS
        rw [fMinusQ25PS_eq_qPochAPPS_25_25]





/-! ## The JTP denominator collapse reused by Theorem 11.6 -/







/-! ## Unit bookkeeping for the reciprocal side -/

@[simp] theorem coeff_zero_constQFactorPS (c : ℂ) (n : ℕ) :
    (constQFactorPS c n).coeff 0 = 1 := by
  simp [constQFactorPS]













/-! ## Closing the remaining product bridge -/

private theorem expand_five_qPochInfPS_eq_qPochAPPS_complex :
    PowerSeries.expand 5 (by decide) (qPochInfPS ℂ) = qPochAPPS ℂ 5 5 := by
  rw [qPochInfPS_eq_tprod ℂ]
  rw [(multipliable_one_sub_X_pow_succ ℂ).map_tprod
    (PowerSeries.expand 5 (by decide))
    (RNotesQseries.Pending.ASDEtaProducts.continuous_expand ℂ 5 (by decide))]
  unfold qPochAPPS
  apply tprod_congr
  intro n
  calc
    PowerSeries.expand 5 (by decide) ((1 : ℂ⟦X⟧) - PowerSeries.X ^ (n + 1))
        = (1 : ℂ⟦X⟧) - PowerSeries.X ^ (5 * (n + 1)) := by
          rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    _ = apFactorPS ℂ 5 5 n := by
          rw [apFactorPS]
          congr 1
          ring

private theorem constQFactorPS_fifth_product {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    (n : ℕ) :
    constQFactorPS 1 n * constQFactorPS ζ n * constQFactorPS (ζ ^ 2) n *
        constQFactorPS (ζ ^ 3) n * constQFactorPS (ζ ^ 4) n =
      apFactorPS ℂ 5 5 n := by
  have hfin :
      (∏ j : Fin 5, constQFactorPS (ζ ^ (j : ℕ)) n) =
        (1 : ℂ⟦X⟧) - PowerSeries.X ^ (5 * (n + 1)) := by
    calc
      (∏ j : Fin 5, constQFactorPS (ζ ^ (j : ℕ)) n)
          = ∏ j : Fin 5,
              ((1 : ℂ⟦X⟧) - PowerSeries.C (ζ ^ (j : ℕ)) *
                PowerSeries.X ^ (n + 1)) := by rfl
      _ = (1 : ℂ⟦X⟧) - (PowerSeries.X ^ (n + 1)) ^ 5 := by
            exact prod_one_sub_primitive_fifth_powerSeries
              (R := ℂ) (μ := ζ) (PowerSeries.X ^ (n + 1)) hζ
      _ = (1 : ℂ⟦X⟧) - PowerSeries.X ^ (5 * (n + 1)) := by
            rw [← pow_mul]
            congr 1
            ring
  have horder :
      constQFactorPS 1 n * constQFactorPS ζ n * constQFactorPS (ζ ^ 2) n *
          constQFactorPS (ζ ^ 3) n * constQFactorPS (ζ ^ 4) n =
        ∏ j : Fin 5, constQFactorPS (ζ ^ (j : ℕ)) n := by
    norm_num [Fin.prod_univ_five]
  rw [horder, hfin]
  -- match the exponent syntactically; `congr 1` would first try (and fail) to close
  -- `X ^ (5 * (n + 1)) = X ^ (5 + 5 * n)` by unfolding power-series multiplication
  rw [apFactorPS, show 5 * (n + 1) = 5 + 5 * n by ring]

private theorem constQPochInfPS_fifth_product {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    constQPochInfPS 1 * constQPochInfPS ζ * constQPochInfPS (ζ ^ 2) *
        constQPochInfPS (ζ ^ 3) * constQPochInfPS (ζ ^ 4) =
      PowerSeries.expand 5 (by decide) (qPochInfPS ℂ) := by
  have hprod : HasProd
      (fun n : ℕ =>
        constQFactorPS 1 n * constQFactorPS ζ n * constQFactorPS (ζ ^ 2) n *
          constQFactorPS (ζ ^ 3) n * constQFactorPS (ζ ^ 4) n)
      (constQPochInfPS 1 * constQPochInfPS ζ * constQPochInfPS (ζ ^ 2) *
        constQPochInfPS (ζ ^ 3) * constQPochInfPS (ζ ^ 4)) := by
    exact
      ((((hasProd_constQFactorPS 1).mul (hasProd_constQFactorPS ζ)).mul
        (hasProd_constQFactorPS (ζ ^ 2))).mul
        (hasProd_constQFactorPS (ζ ^ 3))).mul
        (hasProd_constQFactorPS (ζ ^ 4))
  have hap : HasProd
      (fun n : ℕ => apFactorPS ℂ 5 5 n)
      (constQPochInfPS 1 * constQPochInfPS ζ * constQPochInfPS (ζ ^ 2) *
        constQPochInfPS (ζ ^ 3) * constQPochInfPS (ζ ^ 4)) := by
    convert hprod using 1
    funext n
    exact (constQFactorPS_fifth_product hζ n).symm
  have hap' : HasProd
      (fun n : ℕ => apFactorPS ℂ 5 5 n)
      (PowerSeries.expand 5 (by decide) (qPochInfPS ℂ)) := by
    rw [expand_five_qPochInfPS_eq_qPochAPPS_complex]
    exact hasProd_qPochAPPS ℂ 5 5 (by norm_num)
  exact hap.unique hap'

private theorem zeta_sq_inv_eq_pow_three {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    (ζ ^ 2)⁻¹ = ζ ^ 3 := by
  apply inv_eq_of_mul_eq_one_right
  calc
    ζ ^ 2 * ζ ^ 3 = ζ ^ 5 := by ring
    _ = 1 := hζ.pow_eq_one

theorem section83_rhs_pair14_mul_pair23 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    section83_rhs_pair14 ζ * section83_rhs_pair23 ζ =
      qPochInfPS ℂ * PowerSeries.expand 5 (by decide) (qPochInfPS ℂ) := by
  have hprod := constQPochInfPS_fifth_product hζ
  rw [constQPochInfPS_one] at hprod
  rw [← section83JTPProductPS_eq_rhs_pair14 hζ,
    ← section83JTPProductPS_eq_rhs_pair23 hζ]
  unfold section83JTPProductPS
  rw [zeta_inv_eq_pow_four hζ, zeta_sq_inv_eq_pow_three hζ]
  calc
    (constQPochInfPS 1 * constQPochInfPS ζ * constQPochInfPS (ζ ^ 4)) *
        (constQPochInfPS 1 * constQPochInfPS (ζ ^ 2) * constQPochInfPS (ζ ^ 3))
        = qPochInfPS ℂ *
          (qPochInfPS ℂ * constQPochInfPS ζ * constQPochInfPS (ζ ^ 2) *
            constQPochInfPS (ζ ^ 3) * constQPochInfPS (ζ ^ 4)) := by
          rw [constQPochInfPS_one]
          ring
    _ = qPochInfPS ℂ * PowerSeries.expand 5 (by decide) (qPochInfPS ℂ) := by
          rw [hprod]

theorem section83_quadratic_product {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    (section83A ℂ)^2 - PowerSeries.X * section83A ℂ * section83B ℂ -
        PowerSeries.X^2 * (section83B ℂ)^2 =
      qPochInfPS ℂ * PowerSeries.expand 5 (by decide) (qPochInfPS ℂ) := by
  have hpair := section83_rhs_pair14_mul_pair23 hζ
  have hsum : quinticPeriodAlpha ζ + quinticPeriodBeta ζ = (-1 : ℂ) :=
    quinticPeriod_sum (R := ℂ) hζ
  have hmul : quinticPeriodAlpha ζ * quinticPeriodBeta ζ = (-1 : ℂ) :=
    quinticPeriod_mul (R := ℂ) hζ
  unfold section83_rhs_pair14 section83_rhs_pair23 at hpair
  have hβa : PowerSeries.C (quinticPeriodBeta ζ) * PowerSeries.C (quinticPeriodAlpha ζ) =
      (-1 : ℂ⟦X⟧) := by
    rw [← map_mul, mul_comm (quinticPeriodBeta ζ) (quinticPeriodAlpha ζ), hmul]
    simp
  have hβα : PowerSeries.C (quinticPeriodBeta ζ) + PowerSeries.C (quinticPeriodAlpha ζ) =
      (-1 : ℂ⟦X⟧) := by
    rw [← map_add, add_comm (quinticPeriodBeta ζ) (quinticPeriodAlpha ζ), hsum]
    simp
  rw [← hpair]
  symm
  calc
    (section83A ℂ + PowerSeries.C (quinticPeriodBeta ζ) * PowerSeries.X * section83B ℂ) *
          (section83A ℂ + PowerSeries.C (quinticPeriodAlpha ζ) * PowerSeries.X * section83B ℂ)
        = (section83A ℂ)^2 +
          (PowerSeries.C (quinticPeriodBeta ζ) + PowerSeries.C (quinticPeriodAlpha ζ)) *
            PowerSeries.X * section83A ℂ * section83B ℂ +
          (PowerSeries.C (quinticPeriodBeta ζ) * PowerSeries.C (quinticPeriodAlpha ζ)) *
            PowerSeries.X^2 * (section83B ℂ)^2 := by
          ring
    _ = (section83A ℂ)^2 - PowerSeries.X * section83A ℂ * section83B ℂ -
          PowerSeries.X^2 * (section83B ℂ)^2 := by
          rw [hβα, hβa]
          ring

private theorem map_pentagonal014SeriesPS_rat_complex :
    PowerSeries.map (algebraMap ℚ ℂ) (pentagonal014SeriesPS ℚ) =
      pentagonal014SeriesPS ℂ := by
  ext n
  rw [PowerSeries.coeff_map, coeff_pentagonal014SeriesPS, coeff_pentagonal014SeriesPS]
  unfold pentagonal014Coeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases hk : pentagonal014Exp k = n <;> simp [hk, negOnePowInt]

private theorem map_pentagonal023SeriesPS_rat_complex :
    PowerSeries.map (algebraMap ℚ ℂ) (pentagonal023SeriesPS ℚ) =
      pentagonal023SeriesPS ℂ := by
  ext n
  rw [PowerSeries.coeff_map, coeff_pentagonal023SeriesPS, coeff_pentagonal023SeriesPS]
  unfold pentagonal023Coeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases hk : pentagonal023Exp k = n <;> simp [hk, negOnePowInt]

private theorem pentagonal014Series_mul_pentagonal023Series_eq_qPochInfPS_mul_expand_five_qPochInfPS_complex :
    pentagonal014SeriesPS ℂ * pentagonal023SeriesPS ℂ =
      qPochInfPS ℂ * PowerSeries.expand 5 (by decide) (qPochInfPS ℂ) := by
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
    pentagonal014Series_mul_pentagonal023Series_eq_qPochInfPS_mul_expand_five_qPochInfPS_rat
  rw [map_mul, map_mul, map_pentagonal014SeriesPS_rat_complex,
    map_pentagonal023SeriesPS_rat_complex, map_qPochInfPS (algebraMap ℚ ℂ),
    PowerSeries.map_expand, map_qPochInfPS (algebraMap ℚ ℂ)] at hmap
  exact hmap

private theorem section83B_mul_section83A_eq_expand_five_mul_expand_twentyfive_qPochInfPS :
    section83B ℂ * section83A ℂ =
      PowerSeries.expand 5 (by decide) (qPochInfPS ℂ) *
        PowerSeries.expand 25 (by decide) (qPochInfPS ℂ) := by
  have h := congrArg (PowerSeries.expand 5 (by decide))
    pentagonal014Series_mul_pentagonal023Series_eq_qPochInfPS_mul_expand_five_qPochInfPS_complex
  rw [map_mul, map_mul] at h
  rw [← PowerSeries.expand_mul (p := 5) (hp := by decide) (q := 5) (hq := by decide)
    (qPochInfPS ℂ)] at h
  simpa [section83A, section83B, mul_comm, mul_left_comm, mul_assoc] using h

private theorem map_E5_rat_complex (r : ℕ) :
    PowerSeries.map (algebraMap ℚ ℂ) (E5 ℚ r) = E5 ℂ r := by
  ext n
  rw [PowerSeries.coeff_map]
  unfold E5
  rw [coeff_section5, coeff_section5]
  by_cases hn : n % 5 = r
  · rw [if_pos hn, if_pos hn]
    rw [← PowerSeries.coeff_map]
    rw [map_qPochInfPS (algebraMap ℚ ℂ)]
  · rw [if_neg hn, if_neg hn]
    simp

private theorem E5_zero_mul_two_eq_neg_one_sq_complex :
    E5 ℂ 0 * E5 ℂ 2 = -(E5 ℂ 1)^2 := by
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ))
    E5_zero_mul_two_eq_neg_one_sq_rat
  rw [map_mul, map_neg, map_pow, map_E5_rat_complex 0, map_E5_rat_complex 1,
    map_E5_rat_complex 2] at hmap
  exact hmap

private theorem coeff_zero_apFactorPS_complex {r m n : ℕ} (hr : 0 < r) :
    (apFactorPS ℂ r m n).coeff 0 = 1 := by
  rw [apFactorPS]
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  simp [show ¬0 = r + m * n by omega]

private theorem coeff_zero_partial_apFactorPS_complex {r m : ℕ} (hr : 0 < r) (N : ℕ) :
    (∏ n ∈ Finset.range N, apFactorPS ℂ r m n).coeff 0 = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [ih, coeff_zero_apFactorPS_complex (r := r) (m := m) (n := N) hr]
      ring

private theorem coeff_zero_qPochAPPS_complex {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    (qPochAPPS ℂ r m).coeff 0 = 1 := by
  have hprod := (hasProd_qPochAPPS ℂ r m hm).tendsto_prod_nat
  have hcoeff :
      Tendsto
        (fun N : ℕ => (∏ n ∈ Finset.range N, apFactorPS ℂ r m n).coeff 0)
        atTop (𝓝 ((qPochAPPS ℂ r m).coeff 0)) :=
    ((PowerSeries.WithPiTopology.continuous_coeff ℂ 0).tendsto _).comp hprod
  have hone :
      Tendsto
        (fun N : ℕ => (∏ n ∈ Finset.range N, apFactorPS ℂ r m n).coeff 0)
        atTop (𝓝 (1 : ℂ)) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    exact Filter.Eventually.of_forall fun N =>
      (coeff_zero_partial_apFactorPS_complex (r := r) (m := m) hr N).symm
  exact tendsto_nhds_unique hcoeff hone

private theorem coeff_zero_section83A_complex : (section83A ℂ).coeff 0 = 1 := by
  rw [section83A_eq_rrHDenAtQ5PS_mul_fMinusQ25PS]
  unfold rrHDenAtQ5PS fMinusQ25PS
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  rw [map_mul]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (qPochAPPS ℂ 10 25),
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (qPochAPPS ℂ 15 25),
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply
      (PowerSeries.expand 25 (by decide) (qPochInfPS ℂ))]
  rw [coeff_zero_qPochAPPS_complex (r := 10) (m := 25) (by norm_num) (by norm_num),
    coeff_zero_qPochAPPS_complex (r := 15) (m := 25) (by norm_num) (by norm_num)]
  rw [PowerSeries.coeff_expand]
  simp [coeff_zero_qPochInfPS]

private theorem coeff_zero_E5_zero_complex : (E5 ℂ 0).coeff 0 = 1 := by
  rw [E5, coeff_section5]
  simp [coeff_zero_qPochInfPS]

private theorem isUnit_E5_zero_mul_section83A_add_X_sq_expand25_mul_section83B :
    IsUnit (E5 ℂ 0 * section83A ℂ +
      PowerSeries.X^2 * PowerSeries.expand 25 (by decide) (qPochInfPS ℂ) * section83B ℂ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [map_add]
  have hx : (PowerSeries.X^2 * PowerSeries.expand 25 (by decide) (qPochInfPS ℂ) *
      section83B ℂ).coeff 0 = 0 := by
    rw [show PowerSeries.X^2 * PowerSeries.expand 25 (by decide) (qPochInfPS ℂ) *
        section83B ℂ =
      PowerSeries.X^2 * (PowerSeries.expand 25 (by decide) (qPochInfPS ℂ) *
        section83B ℂ) by ring]
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  rw [hx]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (E5 ℂ 0),
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (section83A ℂ)]
  rw [coeff_zero_E5_zero_complex, coeff_zero_section83A_complex]
  norm_num

theorem E5_zero_mul_section83B_eq_expand_twentyfive_mul_section83A
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    E5 ℂ 0 * section83B ℂ =
      PowerSeries.expand 25 (by decide) (qPochInfPS ℂ) * section83A ℂ := by
  let E0 : ℂ⟦X⟧ := E5 ℂ 0
  let E1 : ℂ⟦X⟧ := E5 ℂ 1
  let E2 : ℂ⟦X⟧ := E5 ℂ 2
  let A : ℂ⟦X⟧ := section83A ℂ
  let B : ℂ⟦X⟧ := section83B ℂ
  let E : ℂ⟦X⟧ := qPochInfPS ℂ
  let F : ℂ⟦X⟧ := PowerSeries.expand 5 (by decide) (qPochInfPS ℂ)
  let W : ℂ⟦X⟧ := PowerSeries.expand 25 (by decide) (qPochInfPS ℂ)
  have hAB : B * A = F * W := by
    simpa [A, B, F, W] using section83B_mul_section83A_eq_expand_five_mul_expand_twentyfive_qPochInfPS
  have hAB' : A * B = F * W := by
    simpa [mul_comm] using hAB
  have hquad : A^2 - PowerSeries.X * A * B - PowerSeries.X^2 * B^2 = E * F := by
    simpa [A, B, E, F] using section83_quadratic_product hζ
  have hE1 : E1 = -PowerSeries.X * W := by
    exact E5_one_eq_neg_X_mul_expand_twentyfive_qPochInfPS ℂ
  have hdissect : E = E0 - PowerSeries.X * W + E2 := by
    calc
      E = E0 + E1 + E2 := by
        simpa [E, E0, E1, E2] using qPochInfPS_five_dissection ℂ
      _ = E0 - PowerSeries.X * W + E2 := by rw [hE1]; ring
  have h02 : E0 * E2 = -PowerSeries.X^2 * W^2 := by
    calc
      E0 * E2 = -E1^2 := by
        simpa [E0, E1, E2] using E5_zero_mul_two_eq_neg_one_sq_complex
      _ = -PowerSeries.X^2 * W^2 := by rw [hE1]; ring
  have hquad0 : A^2 - PowerSeries.X^2 * B^2 = (E0 + E2) * F := by
    calc
      A^2 - PowerSeries.X^2 * B^2 =
          (A^2 - PowerSeries.X * A * B - PowerSeries.X^2 * B^2) +
            PowerSeries.X * (A * B) := by ring
      _ = E * F + PowerSeries.X * (F * W) := by rw [hquad, hAB']
      _ = (E0 + E2) * F := by rw [hdissect]; ring
  let Delta : ℂ⟦X⟧ := E0 * B - W * A
  let Xi : ℂ⟦X⟧ := E2 * A + PowerSeries.X^2 * W * B
  have hlin : A * Delta + B * Xi = 0 := by
    calc
      A * Delta + B * Xi = (E0 + E2) * (A * B) -
          W * (A^2 - PowerSeries.X^2 * B^2) := by
        simp [Delta, Xi]
        ring
      _ = (E0 + E2) * (F * W) -
          W * (A^2 - PowerSeries.X^2 * B^2) := by rw [hAB']
      _ = W * ((E0 + E2) * F - (A^2 - PowerSeries.X^2 * B^2)) := by ring
      _ = 0 := by rw [hquad0]; ring
  have hE0Xi : E0 * Xi = PowerSeries.X^2 * W * Delta := by
    calc
      E0 * Xi = E0 * E2 * A + PowerSeries.X^2 * W * E0 * B := by
        simp [Xi]
        ring
      _ = (-PowerSeries.X^2 * W^2) * A + PowerSeries.X^2 * W * E0 * B := by
        rw [h02]
      _ = PowerSeries.X^2 * W * Delta := by
        simp [Delta]
        ring
  have hDelta_zero_mul : (E0 * A + PowerSeries.X^2 * W * B) * Delta = 0 := by
    calc
      (E0 * A + PowerSeries.X^2 * W * B) * Delta =
          E0 * (A * Delta) + B * (PowerSeries.X^2 * W * Delta) := by ring
      _ = E0 * (A * Delta) + B * (E0 * Xi) := by rw [← hE0Xi]
      _ = E0 * (A * Delta + B * Xi) := by ring
      _ = 0 := by rw [hlin]; ring
  have hunit : IsUnit (E0 * A + PowerSeries.X^2 * W * B) := by
    simpa [E0, A, B, W] using isUnit_E5_zero_mul_section83A_add_X_sq_expand25_mul_section83B
  have hDelta : Delta = 0 := by
    apply hunit.mul_left_inj.mp
    simpa [mul_comm] using hDelta_zero_mul
  change E0 * B = W * A
  simpa [Delta] using sub_eq_zero.mp hDelta







end Ch14Thm116
end PartIII

namespace Pending
namespace Ch16MBIProof

open PowerSeries
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.JTPFormalPSPentagonal





end Ch16MBIProof
end Pending

namespace PartIII
namespace Ch14Thm116

open PowerSeries
open Filter
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.JTPFormalPSPentagonal
open RNotesQseries.Pending.RamanujanQuintic
open RNotesQseries.Pending.RamanujanQuinticJTP
open RNotesQseries.Pending.Ch16MBIProof

































end Ch14Thm116
end PartIII
end RNotesQseries


