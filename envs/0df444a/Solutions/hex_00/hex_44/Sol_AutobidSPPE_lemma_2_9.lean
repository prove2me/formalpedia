-- Prove2me | solution 1 for AutobidSPPE.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:25:49.822135+00:00
-- url     : https://prove2.me/submissions/515539be-1524-410e-b5a4-a6273ebe766d

import Mathlib
import Definitions.hex_9c.hex_60.Def_AutobidSPPE_endpointSpend
import Definitions.hex_3d.hex_6d.Def_AutobidSPPE_spendJac
import Definitions.hex_09.hex_cf.Def_PriceRobust_Stability_ZPMatrix
import Definitions.hex_f7.hex_7f.Def_AutobidSPPE_Lib_DiffB
import Definitions.hex_dc.hex_9e.Def_AutobidSPPE_Lib_LA

open MeasureTheory

namespace AutobidSPPE.B3
open AutobidSPPE.FDA

theorem good_C1 {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) (i : Fin n) (c : ℝ) (hc : 0 < c)
    (hci : c < y i) (u : Fin n → ℝ)
    (hd : ∀ j l, j ≠ l → y j * u j ≠ y l * u l) (hh : ∀ j l, j ≠ l → y j * u j ≠ y l) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiffAt ℝ 1 g y ∧ (fun z => Ft i c z u) =ᶠ[nhds y] g := by
  by_cases h : (Finset.univ.erase i).Nonempty
  · obtain ⟨js, hjsi, -, hev⟩ := ho_local y u i h hd
    have hcz : ∀ᶠ z in nhds y, c < z i :=
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt hci
    rcases lt_or_gt_of_ne (hh js i hjsi) with hlt | hgt
    · have hlt' : ∀ᶠ z in nhds y, z js * u js < z i :=
        ((continuous_apply js).mul continuous_const).continuousAt.eventually_lt
          (continuous_apply i).continuousAt hlt
      refine ⟨fun z : Fin n → ℝ => (z js * u js) * (1 - (z js * u js) * (z i)⁻¹), ?_, ?_⟩
      · have hi : ContDiffAt ℝ 1 (fun z : Fin n → ℝ => z i) y := (contDiff_apply ℝ ℝ i).contDiffAt
        have hj : ContDiffAt ℝ 1 (fun z : Fin n → ℝ => z js * u js) y :=
          ((contDiff_apply ℝ ℝ js).contDiffAt).mul contDiffAt_const
        exact hj.mul (contDiffAt_const.sub (hj.mul (hi.inv (hy i).ne')))
      filter_upwards [hev, hcz, hlt'] with z h1 h2 h3
      have hz0 : 0 < z i := lt_trans hc h2
      simp only [Ft, phi, h1, max_eq_left h2.le, div_eq_mul_inv]
      rw [max_eq_left]
      rw [← div_eq_mul_inv, sub_nonneg, div_le_one hz0]; exact h3.le
    · have hgt' : ∀ᶠ z in nhds y, z i < z js * u js :=
        (continuous_apply i).continuousAt.eventually_lt
          ((continuous_apply js).mul continuous_const).continuousAt hgt
      refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
      filter_upwards [hev, hcz, hgt'] with z h1 h2 h3
      have hz0 : 0 < z i := lt_trans hc h2
      simp only [Ft, phi, h1, max_eq_left h2.le]
      rw [max_eq_right, mul_zero]
      rw [sub_nonpos, le_div_iff₀ hz0]; linarith
  · refine ⟨fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun z => ?_⟩
    simp [Ft, phi, highestOther, h]

/-- the box measure -/
noncomputable def μr (n : ℕ) : Measure (Fin n → ℝ) :=
  (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)

instance (n : ℕ) : IsFiniteMeasure (μr n) := by
  unfold μr
  exact isFiniteMeasure_restrict.2 (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne

theorem memI (n : ℕ) : ∀ᵐ u ∂(μr n), ∀ j, 0 ≤ u j ∧ u j ≤ 1 := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with u hu
  exact fun j => hu j (Set.mem_univ _)

/-- the open set -/
def Sset {n : ℕ} (i : Fin n) (c : ℝ) : Set (Fin n → ℝ) := {z | (∀ j, 0 < z j) ∧ c < z i}

theorem Sset_nhds {n : ℕ} (i : Fin n) (c : ℝ) (z : Fin n → ℝ) (hz : z ∈ Sset i c) :
    Sset i c ∈ nhds z := by
  have h1 : ∀ᶠ x in nhds z, ∀ j, 0 < x j := by
    rw [Filter.eventually_all]
    intro j
    exact continuousAt_const.eventually_lt (continuous_apply j).continuousAt (hz.1 j)
  have h2 : ∀ᶠ x in nhds z, c < x i :=
    continuousAt_const.eventually_lt (continuous_apply i).continuousAt hz.2
  exact h1.and h2

theorem Ft_lip {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (u : Fin n → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (x y : Fin n → ℝ) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    ‖Ft i c x u - Ft i c y u‖ ≤ 2 * ‖x - y‖ := by
  have hu' : ∀ j, |u j| ≤ 1 := fun j => abs_le.2 ⟨by linarith [(hu j).1], (hu j).2⟩
  have ht : 0 ≤ highestOther x u i := ho_nonneg x u i (fun j => (hx j).le) (fun j => (hu j).1)
  have ht' : 0 ≤ highestOther y u i := ho_nonneg y u i (fun j => (hy j).le) (fun j => (hu j).1)
  have h1 := phi_lip (max (x i) c) (max (y i) c) _ _ (lt_of_lt_of_le hc0 (le_max_right _ _))
    (lt_of_lt_of_le hc0 (le_max_right _ _)) ht ht'
  have h2 := ho_lip x y u i hu'
  have h3 : |max (x i) c - max (y i) c| ≤ ‖x - y‖ :=
    (abs_max_sub_max_le_abs _ _ _).trans (by
      have := norm_le_pi_norm (x - y) i
      simpa [Real.norm_eq_abs] using this)
  rw [Real.norm_eq_abs]
  simp only [Ft]
  linarith

theorem Ft_bound {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (u : Fin n → ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    ‖Ft i c y u‖ ≤ ‖y‖ := by
  have hu' : ∀ j, |u j| ≤ 1 := fun j => abs_le.2 ⟨by linarith [(hu j).1], (hu j).2⟩
  have ht' : 0 ≤ highestOther y u i := ho_nonneg y u i (fun j => (hy j).le) (fun j => (hu j).1)
  have h0 : highestOther (0 : Fin n → ℝ) u i = 0 := by
    unfold highestOther; split_ifs <;> simp
  have h2 := ho_lip y 0 u i hu'
  rw [h0, sub_zero, sub_zero, abs_of_nonneg ht'] at h2
  have h1 := phi_lip (max (y i) c) (max (y i) c) _ 0 (lt_of_lt_of_le hc0 (le_max_right _ _))
    (lt_of_lt_of_le hc0 (le_max_right _ _)) ht' le_rfl
  simp only [phi, zero_mul, sub_zero, sub_self, abs_zero, add_zero, abs_of_nonneg ht'] at h1
  rw [Real.norm_eq_abs]
  simp only [Ft, phi]
  linarith

theorem Ft_meas {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (x : Fin n → ℝ) :
    AEStronglyMeasurable (fun u => Ft i c x u) (μr n) :=
  ((Ft_cont i c hc0).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable

theorem Fd_meas {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (x : Fin n → ℝ) :
    AEStronglyMeasurable (fun u => fderiv ℝ (fun z => Ft i c z u) x) (μr n) := by
  have hm := measurable_fderiv_with_param ℝ (f := fun u z => Ft i c z u) (Ft_cont i c hc0)
  exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

theorem good_ae {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    ∀ᵐ u ∂(μr n), (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧ (∀ j l, j ≠ l → y j * u j ≠ y l * u l) ∧
      (∀ j l, j ≠ l → y j * u j ≠ y l) := by
  have h := ae_good y hy
  rw [valueLaw_one_eq] at h
  exact h

theorem ES_hasFDeriv {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (y : Fin n → ℝ)
    (hyS : y ∈ Sset i c) :
    HasFDerivAt (fun z => endpointSpend z i)
      (∫ u, fderiv ℝ (fun z => Ft i c z u) y ∂(μr n)) y := by
  have hy := hyS.1
  have hci := hyS.2
  have hsn := Sset_nhds i c y hyS
  have heq : (fun z => endpointSpend z i) =ᶠ[nhds y] fun z => ∫ u, Ft i c z u ∂(μr n) := by
    filter_upwards [hsn] with z hz
    have hz0 : 0 < z i := lt_trans hc0 hz.2
    simp only [endpointSpend, if_pos hz0, valueLaw_one_eq, μr]
    simp only [Ft, phi, max_eq_left hz.2.le]
  have hlip : ∀ᵐ u ∂(μr n), ∀ x ∈ Sset i c, ‖Ft i c x u - Ft i c y u‖ ≤ 2 * ‖x - y‖ := by
    filter_upwards [memI n] with u hu x hx
    exact Ft_lip i c hc0 u hu x y hx.1 hy
  have hint : Integrable (fun u => Ft i c y u) (μr n) := by
    refine Integrable.mono' (integrable_const ‖y‖) (Ft_meas i c hc0 y) ?_
    filter_upwards [memI n] with u hu
    exact Ft_bound i c hc0 u hu y hy
  have hdiff : ∀ᵐ u ∂(μr n), HasFDerivAt (fun z => Ft i c z u)
      (fderiv ℝ (fun z => Ft i c z u) y) y := by
    filter_upwards [good_ae y hy] with u hu
    exact (good_diff y hy i c hc0 hci u hu.2.1 hu.2.2).hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μr n)
    (F := fun z u => Ft i c z u) (F' := fun u => fderiv ℝ (fun z => Ft i c z u) y)
    (bound := fun _ => 2) hsn (fun x _ => Ft_meas i c hc0 x) hint (Fd_meas i c hc0 y) hlip
    (integrable_const 2) hdiff
  exact key.2.congr_of_eventuallyEq heq

theorem Fd_cont {n : ℕ} (i : Fin n) (c : ℝ) (hc0 : 0 < c) (y : Fin n → ℝ)
    (hyS : y ∈ Sset i c) :
    ContinuousAt (fun x => ∫ u, fderiv ℝ (fun z => Ft i c z u) x ∂(μr n)) y := by
  have hsn := Sset_nhds i c y hyS
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => 2)
    (Filter.Eventually.of_forall fun x => Fd_meas i c hc0 x) ?_ (integrable_const 2) ?_
  · filter_upwards [hsn] with x hx
    filter_upwards [memI n] with u hu
    refine norm_fderiv_le_of_lip' ℝ (by norm_num) ?_
    filter_upwards [Sset_nhds i c x hx] with x' hx'
    exact Ft_lip i c hc0 u hu x' x hx'.1 hx.1
  · filter_upwards [good_ae y hyS.1] with u hu
    obtain ⟨g, hg, hev⟩ := good_C1 y hyS.1 i c hc0 hyS.2 u hu.2.1 hu.2.2
    have h1 : fderiv ℝ (fun z => Ft i c z u) =ᶠ[nhds y] fderiv ℝ g := hev.fderiv
    exact (hg.continuousAt_fderiv one_ne_zero).congr h1.symm

theorem ES_C1 {n : ℕ} :
    ContDiffOn ℝ 1 (fun y : Fin n → ℝ => fun i => endpointSpend y i) {y | ∀ i, 0 < y i} := by
  rw [contDiffOn_pi]
  intro i y hy
  refine ContDiffAt.contDiffWithinAt ?_
  have hy' : ∀ j, 0 < y j := hy
  set c := y i / 2 with hc
  have hc0 : 0 < c := by have := hy' i; positivity
  have hyS : y ∈ Sset i c := ⟨hy', by have := hy' i; linarith⟩
  rw [contDiffAt_one_iff]
  refine ⟨fun x => ∫ u, fderiv ℝ (fun z => Ft i c z u) x ∂(μr n), Sset i c,
    Sset_nhds i c y hyS, fun x hx => (Fd_cont i c hc0 x hx).continuousWithinAt,
    fun x hx => ES_hasFDeriv i c hc0 x hx⟩

theorem pmat {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) :
    PriceRobust.Stability.IsPMatrix (spendJac y) ∧
      PriceRobust.Stability.IsPMatrix (spendJac y * Matrix.diagonal y) := by
  obtain ⟨J, hJ, hE, hU, hP, -, -⟩ := ES_jac hn y hy
  have hJeq : spendJac y = J := by
    unfold spendJac
    rw [hJ.fderiv]
    simp
  rw [hJeq]
  have hdet : ∀ S : Finset (Fin n), S.Nonempty →
      0 < (J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n))).det := by
    intro S _
    have h := det_jac_ge y (fun i => endpointSpend y i) J hy hE hU hP S
      (fun i _ => ES_pos hn y hy i)
    refine lt_of_lt_of_le (Finset.prod_pos fun i _ => ?_) h
    have := ES_pos hn y hy i
    have := hy i
    positivity
  refine ⟨hdet, fun S hS => ?_⟩
  have : (J * Matrix.diagonal y).submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n)) =
      J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n)) *
        Matrix.diagonal (fun x : S => y x) := by
    ext a b
    simp [Matrix.mul_diagonal]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_pos (hdet S hS) (Finset.prod_pos fun i _ => hy i)

end AutobidSPPE.B3

open AutobidSPPE in
theorem solution {n : ℕ} (hn : 2 ≤ n) :
    ContDiffOn ℝ 1 (fun y : Fin n → ℝ => fun i => endpointSpend y i) {y | ∀ i, 0 < y i} ∧
    ∀ y : Fin n → ℝ, (∀ i, 0 < y i) →
      PriceRobust.Stability.IsPMatrix (spendJac y) ∧
      PriceRobust.Stability.IsPMatrix (spendJac y * Matrix.diagonal y) :=
  ⟨AutobidSPPE.B3.ES_C1, fun y hy => AutobidSPPE.B3.pmat hn y hy⟩
