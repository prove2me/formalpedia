-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:02:20.292902+00:00
-- url     : https://prove2.me/submissions/9f393fb9-19d5-4d68-8033-2e6402ef2389

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_8e.hex_c8.Thm_Auto_aux_singlyCancellativeA2_sourceCorner_eq_AProduct
public import Theorems.hex_88.hex_d3.Thm_Auto_aux_singlyCancellativeA2SourceSquareReorder_apply
public import Theorems.hex_fd.hex_ea.Thm_Auto_aux_coordinateSum_oldPrismTail

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ)
    (hk : 1 ≤ k) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (s : aux_singlyCancellativeA2GroupedSource k d) :
    aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
      aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s =
      aux_singlyCancellativeWeightedAIntegrand (k + 1 + d) k hk (by omega) rho phi F
        ((aux_singlyCancellativeA2SourceSquareReorder k d s).1,
          (aux_singlyCancellativeA2SourceSquareReorder k d s).2.1) *
      aux_singlyCancellativeWeightedAIntegrand (k + 1 + d) k hk (by omega) rho phi F
        ((aux_singlyCancellativeA2SourceSquareReorder k d s).1,
          (aux_singlyCancellativeA2SourceSquareReorder k d s).2.2) := by
  rcases s with ⟨⟨⟨a0, a1⟩, x⟩, t⟩
  rcases a0 with ⟨y0, r0⟩
  rcases a1 with ⟨y1, r1⟩
  rw [aux_singlyCancellativeA2SourceSquareReorder_apply,
    aux_singlyCancellativeA2_sourceCorner_eq_AProduct]
  change
    (|rho (y1 - y0, coordinateSum y0 + t + coordinateSum x)| *
      phi (r0 - t) * phi (r1 - t)) *
        (aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F
          (y0, y1) r0 (aux_oldPrismTail k d x) *
        aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F
          (y0, y1) r1 (aux_oldPrismTail k d x)) =
      (Real.sqrt |rho (y1 - y0,
          coordinateSum y0 + t + coordinateSum (aux_oldPrismTail k d x))| *
        (phi (r0 - t) *
          aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F
            (y0, y1) r0 (aux_oldPrismTail k d x))) *
      (Real.sqrt |rho (y1 - y0,
          coordinateSum y0 + t + coordinateSum (aux_oldPrismTail k d x))| *
        (phi (r1 - t) *
          aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F
            (y0, y1) r1 (aux_oldPrismTail k d x)))
  rw [aux_coordinateSum_oldPrismTail]
  nth_rw 1 [← Real.mul_self_sqrt (abs_nonneg (rho (y1 - y0,
    coordinateSum y0 + t + coordinateSum x)))]
  ring
end Auto
