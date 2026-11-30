-- Prove2me | solution 1 for Auto.aux_doublyCancellativeLift_eq_singlyCancellativeLift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:23:25.090362+00:00
-- url     : https://prove2.me/submissions/bcfb4040-544d-41a8-9d62-94296b3524bc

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
    (k J : ℕ) (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ) :
    doublyCancellativeLift (k + 1) J (by omega) rho phi =
      singlyCancellativeLift k J rho phi := by
  funext u
  unfold doublyCancellativeLift singlyCancellativeLift
  simp only [Nat.succ_sub_one]
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [] with q
  have hvec : (fun i : Fin k => u.1 ⟨i.1, by omega⟩) =
      fun i => u.1 i.castSucc := by
    funext i
    exact congrArg u.1 (Fin.ext rfl)
  have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
  rw [hvec, hlast]
end Auto
