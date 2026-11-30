-- Prove2me | solution 1 for Superorthogonal.pointwise_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:23:41.77019+00:00
-- url     : https://prove2.me/submissions/5bf13634-19ca-4ab7-b62c-bc6b0da918f4

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_9a.hex_c0.Def_LeanSuperorthogonality_Auto_MainTheorem
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Definitions.hex_6b.hex_d9.Def_LeanSuperorthogonality_Theorems
public import Theorems.hex_ce.hex_14.Thm_Superorthogonal_Auto_pointwise_estimate


set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
open Superorthogonal
open MeasureTheory Nat Set Complex SchwartzMap Function FourierTransform
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*}
variable {r : ℕ}
open GPRY
variable [Countable ι]
variable {k : ℕ}
namespace Superorthogonal
theorem _root_.solution (hk : 2 ≤ k) (a : Fin k → ι → ℂ) (ha : ∀ i, Summable (fun j ↦ ‖a i j‖)) :
    ‖Q a - ∏ i, s (a i)‖ₑ ≤
      (((k)! - 1 : ENNReal) * (B hk a) ^ 2 * (max (A hk a) (B hk a)) ^ (k - 2)) :=
  Auto.pointwise_estimate hk a ha
end Superorthogonal
