-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2_eq_liftPrism
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:31.464842+00:00
-- url     : https://prove2.me/submissions/fe61dff6-4e47-4e06-92e6-69d3adba6bb9

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_4c.hex_7f.Thm_Auto_aux_singlyCancellativeA2_raw_coordinate_identity
public import Theorems.hex_72.hex_11.Thm_Auto_aux_singlyCancellativeLift_prismForm_expand_A2Target
public import Theorems.hex_72.hex_52.Thm_Auto_aux_singlyCancellativeA2_weightedSquare_eq_source
public import Theorems.hex_f0.hex_f6.Thm_Auto_aux_integrable_singlyCancellativeA2SourceIntegrand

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
    (k d J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    (∑ j : Fin J, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k (rho j) p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) (phi j) F p| ^
          (2 : ℝ)) =
      prismBrascampLiebForm (k + 1 + d) (k + 1) (by omega) (by omega)
        (singlyCancellativeLift k J rho phi) (fun i x => F i x) := by
  calc
    (∑ j : Fin J, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k (rho j) p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) (phi j) F p| ^
          (2 : ℝ)) =
        ∑ j : Fin J, ∫ s : aux_singlyCancellativeA2GroupedSource k d,
          aux_singlyCancellativeA2SourceKernelFactor k d (rho j) (phi j) s *
            aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s := by
          apply Finset.sum_congr rfl
          intro j _
          exact aux_singlyCancellativeA2_weightedSquare_eq_source k d hk
            (rho j) (phi j) F
            (aux_integrable_singlyCancellativeA2SourceIntegrand k d hk
              (rho j) (hrho j) (phi j) (hphi j) F)
    _ = ∑ j : Fin J, ∫ z : aux_singlyCancellativeA2Target k d,
          aux_singlyCancellativeA2TargetKernelFactor k d (rho j) (phi j) z *
            aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z := by
          apply Finset.sum_congr rfl
          intro j _
          exact aux_singlyCancellativeA2_raw_coordinate_identity k d hk
            (rho j) (phi j) (fun i x => F i x)
    _ = prismBrascampLiebForm (k + 1 + d) (k + 1) (by omega) (by omega)
          (singlyCancellativeLift k J rho phi) (fun i x => F i x) :=
      (aux_singlyCancellativeLift_prismForm_expand_A2Target k d J hJ hk
        rho phi hrho hphi F).symm
end Auto
