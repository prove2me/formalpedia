-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawB2_eq_liftPrism
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:22.306505+00:00
-- url     : https://prove2.me/submissions/a68999c8-227d-47d9-a2bc-dfd4c6cb9d9f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_09.hex_23.Thm_Auto_aux_singlyCancellativeA2_eq_liftPrism
public import Theorems.hex_09.hex_ff.Thm_Auto_aux_doublyCancellativeLift_eq_singlyCancellativeLift
public import Theorems.hex_1d.hex_a7.Thm_Auto_aux_doublyCancellativeCSRawB2_eq_swappedRawA2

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
    (k J : ℕ) (hJ : 1 ≤ J)
    (rho : Fin J → KKernel (k + 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (∑ j : Fin J,
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
          aux_doublyCancellativeCSRawB k (phi j) F p| ^ (2 : ℝ)) =
      prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1)
        (Nat.succ_le_succ (Nat.zero_le (k + 1))) le_rfl
        (doublyCancellativeLift (k + 1 + 1) J (Nat.succ_le_succ (Nat.zero_le (k + 1))) rho phi)
        (fun i x => F (Equiv.swap (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 1 + 1))
          (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 1 + 1)) i) x) := by
  have hsum :
      (∑ j : Fin J,
        ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
          |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
            aux_doublyCancellativeCSRawB k (phi j) F p| ^ (2 : ℝ)) =
        ∑ j : Fin J,
          ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
            |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
              aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
                (phi j)
                (fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
                  (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i)) p| ^ (2 : ℝ) := by
    apply Finset.sum_congr rfl
    intro j _
    exact aux_doublyCancellativeCSRawB2_eq_swappedRawA2 k (rho j) (phi j) F
  have hA := aux_singlyCancellativeA2_eq_liftPrism (k + 1) 0 J hJ (by omega)
    rho phi hrho hphi
    (fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
      (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i))
  calc
    (∑ j : Fin J,
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
          aux_doublyCancellativeCSRawB k (phi j) F p| ^ (2 : ℝ)) =
        ∑ j : Fin J,
          ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
            |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
              aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
                (phi j)
                (fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
                  (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i)) p| ^ (2 : ℝ) := hsum
    _ = prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) (by omega)
          (singlyCancellativeLift (k + 1) J rho phi)
          (fun i x => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
            (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i) x) := by
              simpa using hA
    _ = prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1) (by omega) (by omega)
          (doublyCancellativeLift (k + 1 + 1) J (by omega) rho phi)
          (fun i x => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
            (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i) x) := by
              rw [aux_doublyCancellativeLift_eq_singlyCancellativeLift]
end Auto
