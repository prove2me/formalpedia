-- Prove2me | solution 1 for Auto.doublyCancellativeCauchySchwarz_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:38.279816+00:00
-- url     : https://prove2.me/submissions/b899c149-81fc-44d8-a6c4-352e26cf5ddd

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_57.hex_dc.Thm_Auto_aux_doublyCancellativeCauchySchwarz_bound_succSucc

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
    (n J : ℕ) (hn : 2 ≤ n) (hJ : 1 ≤ J)
    (rho : Fin J → KKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    |prismBrascampLiebForm n (n - 1) (by omega) (by omega)
      (doublyCancellativeKernel n J rho phi) (fun i x => F i x)| ≤
      sSup (Set.range (fun G : NormalizedFunctionTuple n =>
        |prismBrascampLiebForm n n (by omega) le_rfl
          (doublyCancellativeLift n J (by omega) rho phi)
          (fun i x => G.1 i x)|)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      simpa only [Nat.succ_sub_one] using
        aux_doublyCancellativeCauchySchwarz_bound_succSucc k J hJ rho phi hrho hphi F hF
end Auto
