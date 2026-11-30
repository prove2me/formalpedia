-- Prove2me | solution 1 for Auto.aux_singlyCancellative_prismForm_expand_original
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:07:20.703467+00:00
-- url     : https://prove2.me/submissions/fd41bab2-886a-4005-908f-bf175839cbcb

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_0a.hex_cb.Thm_Auto_aux_integrable_singlyCancellativeOriginalIntegrand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn (singlyCancellativeKernel k J rho phi)
      (fun i x => F i x) =
      ∑ j, ∫ p : ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ,
        aux_singlyCancellativeOriginalIntegrand n k hk hkn (rho j) (phi j) F p := by
  classical
  have _hJ := hJ
  let P : (RealVector k × RealVector k) → RealVector (n - k + 1) → ℝ := fun y x =>
    ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
      F (prismIndex hk hkn i) (prismPoint hk hkn y x h i)
  let H : Fin J → ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ → ℝ :=
    fun j p => aux_singlyCancellativeOriginalIntegrand n k hk hkn (rho j) (phi j) F p
  have hH (j : Fin J) : Integrable (H j) := by
    simpa [H] using aux_integrable_singlyCancellativeOriginalIntegrand n k hk hkn
      (rho j) (hrho j) (phi j) (hphi j) F
  let Q : Fin J → (RealVector k × RealVector k) × RealVector (n - k + 1) → ℝ :=
    fun j yx => ∫ q : ℝ, H j (yx, q)
  have hQ (j : Fin J) : Integrable (Q j) := by
    simpa [Q] using (hH j).integral_prod_left
  have hQsum : Integrable (fun yx :
      (RealVector k × RealVector k) × RealVector (n - k + 1) => ∑ j, Q j yx) :=
    integrable_finsetSum Finset.univ (fun j _ => hQ j)
  have hQ_apply (j : Fin J) (y : RealVector k × RealVector k)
      (x : RealVector (n - k + 1)) :
      Q j (y, x) =
        (∫ q : ℝ, rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - q) * phi j q) *
          P y x := by
    change (∫ q : ℝ, H j ((y, x), q)) = _
    change (∫ q : ℝ,
      (rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - q) * phi j q) * P y x) = _
    exact integral_mul_const _ _
  unfold prismBrascampLiebForm singlyCancellativeKernel
  change (∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k + 1),
      (∑ j, ∫ q : ℝ,
        rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - q) * phi j q) * P y x) = _
  calc
    (∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k + 1),
        (∑ j, ∫ q : ℝ,
          rho j (y.2 - y.1, coordinateSum y.1 + coordinateSum x - q) * phi j q) * P y x) =
        ∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k + 1),
          ∑ j, Q j (y, x) := by
          apply integral_congr_ae
          filter_upwards [] with y
          apply integral_congr_ae
          filter_upwards [] with x
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          rw [hQ_apply]
    _ = ∫ yx : (RealVector k × RealVector k) × RealVector (n - k + 1),
        ∑ j, Q j yx := by
          simpa only [Measure.volume_eq_prod] using
            (integral_prod (fun yx : (RealVector k × RealVector k) ×
              RealVector (n - k + 1) => ∑ j, Q j yx) hQsum).symm
    _ = ∑ j, ∫ yx : (RealVector k × RealVector k) × RealVector (n - k + 1), Q j yx := by
          exact integral_finsetSum Finset.univ (fun j _ => hQ j)
    _ = ∑ j, ∫ p : ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ,
        H j p := by
          apply Finset.sum_congr rfl
          intro j _
          simpa only [Measure.volume_eq_prod] using (integral_prod (H j) (hH j)).symm
    _ = _ := by rfl
end Auto
