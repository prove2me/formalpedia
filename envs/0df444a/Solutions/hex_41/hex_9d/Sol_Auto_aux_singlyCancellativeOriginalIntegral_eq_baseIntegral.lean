-- Prove2me | solution 1 for Auto.aux_singlyCancellativeOriginalIntegral_eq_baseIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:28:33.244405+00:00
-- url     : https://prove2.me/submissions/5301e653-2462-4b19-8fec-ddac326f4159

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_68.hex_be.Thm_Auto_aux_measurePreserving_singlyCancellativeBaseChangeGeneral
public import Theorems.hex_73.hex_ac.Thm_Auto_aux_singlyCancellativeOriginalIntegrand_comp_baseChangeGeneral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hmeas : AEStronglyMeasurable
      (aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F) volume) :
    (∫ p : ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ,
      aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F p) =
    ∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
      aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F p := by
  have hmp : MeasurePreserving (aux_singlyCancellativeBaseChangeGeneral n k)
      (volume : Measure ((RealVector k × RealVector k) ×
        (ℝ × (ℝ × RealVector (n - k)))))
      (volume : Measure (((RealVector k × RealVector k) ×
        RealVector (n - k + 1)) × ℝ)) :=
    aux_measurePreserving_singlyCancellativeBaseChangeGeneral n k
  have hchange := MeasureTheory.integral_map hmp.measurable.aemeasurable
    (show AEStronglyMeasurable
      (aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F)
      (Measure.map (aux_singlyCancellativeBaseChangeGeneral n k) volume) by
        simpa [hmp.map_eq] using hmeas)
  rw [hmp.map_eq] at hchange
  calc
    (∫ p : ((RealVector k × RealVector k) × RealVector (n - k + 1)) × ℝ,
        aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F p) =
      ∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
        aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F
          (aux_singlyCancellativeBaseChangeGeneral n k p) :=
          by simpa [aux_singlyCancellativeBaseChangeGeneral] using hchange
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with p
      exact congrFun
        (aux_singlyCancellativeOriginalIntegrand_comp_baseChangeGeneral n k hk hkn rho phi F) p
end Auto
