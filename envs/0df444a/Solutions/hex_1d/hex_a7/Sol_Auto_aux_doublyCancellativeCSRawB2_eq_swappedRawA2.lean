-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawB2_eq_swappedRawA2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:26:16.595042+00:00
-- url     : https://prove2.me/submissions/82b23af1-32bf-45ae-b117-1b6a4cbe7a2d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_49.hex_6c.Thm_Auto_aux_measurePreserving_doublyCancellativeCSPairingSwap
public import Theorems.hex_1b.hex_97.Thm_Auto_aux_doublyCancellativeCSRawB_eq_swappedRawA
public import Theorems.hex_00.hex_14.Thm_Auto_aux_doublyCancellativeCSPairingSwapEquiv_coe
public import Theorems.hex_7f.hex_d0.Thm_Auto_aux_doublyCancellativeCSRawR_swap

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
    (k : ℕ) (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
        aux_doublyCancellativeCSRawB k phi F p| ^ (2 : ℝ)) =
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
          aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1)
            (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_succ (k + 1))
            phi
            (fun i => F (Equiv.swap (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 1 + 1))
              (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 1 + 1)) i)) p| ^ (2 : ℝ) := by
  let e := aux_doublyCancellativeCSPairingSwapEquiv k
  have he : MeasurePreserving (e :
      aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) →
        aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) volume volume := by
    rw [aux_doublyCancellativeCSPairingSwapEquiv_coe]
    exact aux_measurePreserving_doublyCancellativeCSPairingSwap k
  let g : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) → ℝ := fun p =>
    |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
      aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi
        (fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
          (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i)) p| ^ (2 : ℝ)
  have hpoint (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) :
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
        aux_doublyCancellativeCSRawB k phi F p| ^ (2 : ℝ) = g (e p) := by
    have hep : e p = aux_doublyCancellativeCSPairingSwap k p :=
      congrFun (aux_doublyCancellativeCSPairingSwapEquiv_coe k) p
    dsimp [g]
    rw [hep, aux_doublyCancellativeCSRawB_eq_swappedRawA,
      aux_doublyCancellativeCSRawR_swap]
  calc
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
        aux_doublyCancellativeCSRawB k phi F p| ^ (2 : ℝ)) =
        ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1), g (e p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          exact hpoint p
    _ = ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1), g p :=
      he.integral_comp' g
    _ = _ := rfl
end Auto
