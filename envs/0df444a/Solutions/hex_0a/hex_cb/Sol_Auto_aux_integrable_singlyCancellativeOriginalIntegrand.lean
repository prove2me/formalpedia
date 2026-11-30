-- Prove2me | solution 1 for Auto.aux_integrable_singlyCancellativeOriginalIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:54:12.283132+00:00
-- url     : https://prove2.me/submissions/446e1287-5fd9-478c-b2ef-f19e53f11ea5

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_e2.hex_3f.Thm_Auto_aux_integrable_singlyCancellativeExpandedPrismIntegrand
public import Theorems.hex_9f.hex_b9.Thm_Auto_aux_measurable_singlyCancellativeOriginalIntegrand
public import Theorems.hex_4c.hex_f1.Thm_Auto_aux_measurePreserving_singlyCancellativeGlobalToOriginal
public import Theorems.hex_61.hex_dd.Thm_Auto_aux_singlyCancellativeOriginalIntegrand_comp_globalToOriginal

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
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F) := by
  have hglobal : Integrable
      (aux_singlyCancellativeGlobalOriginalIntegrand n k hk hkn rho phi F) := by
    change Integrable (fun p : ((RealVector k × ℝ) × ℝ) × RealVector n =>
      aux_singlyCancellativeExpandedKernel k rho phi p.1 *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i)
            (aux_prismPullback n k hkn h i p.1.1.1 p.1.1.2 p.2))
    exact aux_integrable_singlyCancellativeExpandedPrismIntegrand n k hk hkn
      rho hrho phi hphi F
  have hcomp : Integrable (aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F ∘
      aux_singlyCancellativeGlobalToOriginal n k hkn) := by
    rw [aux_singlyCancellativeOriginalIntegrand_comp_globalToOriginal]
    exact hglobal
  have hmeas : AEStronglyMeasurable
      (aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F) volume :=
    (aux_measurable_singlyCancellativeOriginalIntegrand n k hk hkn rho hrho
      phi hphi F).aestronglyMeasurable
  exact ((aux_measurePreserving_singlyCancellativeGlobalToOriginal n k hkn).integrable_comp
    hmeas).mp hcomp
end Auto
