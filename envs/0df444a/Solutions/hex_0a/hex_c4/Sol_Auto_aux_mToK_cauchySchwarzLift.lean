-- Prove2me | solution 1 for Auto.aux_mToK_cauchySchwarzLift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:19:57.345974+00:00
-- url     : https://prove2.me/submissions/bb5502d9-53ee-4b0e-80b0-2f012f85c209

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_b6.hex_57.Thm_Auto_aux_mToK_cauchySchwarzLift_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (hk : 1 ≤ k) (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    mToK (k + 1) (by omega) (cauchySchwarzLift rho phi) =
      singlyCancellativeLift k J
        (fun j => mToK k hk (fun y => |rho j y|)) phi := by
  cases k with
  | zero => omega
  | succ d =>
      simpa [Nat.succ_eq_add_one] using
        aux_mToK_cauchySchwarzLift_succ d J rho phi hrho hphi
end Auto
