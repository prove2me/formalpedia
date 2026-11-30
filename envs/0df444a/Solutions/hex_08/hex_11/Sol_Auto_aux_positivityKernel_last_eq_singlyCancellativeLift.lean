-- Prove2me | solution 1 for Auto.aux_positivityKernel_last_eq_singlyCancellativeLift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:04.123708+00:00
-- url     : https://prove2.me/submissions/6be319ce-35b1-4b4a-879e-1d7e04a0814f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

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
    (k : ℕ) (rho : KKernel k) (hrho_nonneg : ∀ u, 0 ≤ rho u)
    (phi : ℝ → ℝ) :
    positivityKernel k rho phi (Fin.last k) =
      singlyCancellativeLift k 1 (fun _ => rho) (fun _ => phi) := by
  funext u
  unfold positivityKernel singlyCancellativeLift
  rw [Fin.sum_univ_one]
  apply integral_congr_ae
  filter_upwards [] with q
  rw [abs_of_nonneg]
  · congr 3
    apply Prod.ext
    · funext j
      simp [eraseVector]
    · rfl
  · exact hrho_nonneg _
end Auto
