-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawB_eq_swappedRawA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:29.30524+00:00
-- url     : https://prove2.me/submissions/55d81393-4192-474c-a831-caf5f38df6f3

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_f0.hex_39.Thm_Auto_aux_doublyCancellativeCSPairingSwap_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) :
    aux_doublyCancellativeCSRawB k phi F p =
      aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi
        (fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
          (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i))
        (aux_doublyCancellativeCSPairingSwap k p) := by
  classical
  rcases p with ⟨y, t, z⟩
  rw [aux_doublyCancellativeCSPairingSwap_apply]
  unfold aux_doublyCancellativeCSRawB aux_singlyCancellativeCSRawA
  apply integral_congr_ae
  filter_upwards [] with s
  congr 1
  unfold aux_singlyCancellativeBProduct aux_singlyCancellativeAProduct
  apply Finset.prod_congr rfl
  intro h _
  let i0 : Fin (k + 1 + 1 - (k + 1)) := ⟨0, by omega⟩
  let instUnique : Unique (Fin (k + 1 + 1 - (k + 1))) :=
    { default := i0
      uniq := by
        intro i
        apply Fin.ext
        omega }
  let : Unique (Fin (k + 1 + 1 - (k + 1))) := instUnique
  rw [Finset.univ_unique]
  rw [Finset.prod_singleton]
  change (F (prismIndex (by omega) (by omega)
      (0 : Fin (k + 1 + 1 - (k + 1) + 1)))
      (concatVector (k + 1 + 1) (k + 1) (by omega) (cubeCorner y h) (fun _ => s))) =
    F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
      (⟨k + 1, by omega⟩ : Fin (k + 1 + 1))
      (prismIndex (by omega) (by omega) i0.succ))
      (prismPoint (by omega) (by omega) y
        (Fin.cons s (fun _ : Fin (k + 1 + 1 - (k + 1)) => t)) h i0.succ)
  simp only [prismIndex, add_tsub_cancel_right, Fin.coe_ofNat_eq_mod,
    add_tsub_cancel_left, Nat.reduceAdd, Nat.zero_mod, add_zero, Fin.succ_mk,
    zero_add, Equiv.swap_apply_right, prismPoint, i0]
  congr 1
  congr 1
  funext q
  have hq : q = i0 := instUnique.uniq q
  subst q
  unfold eraseVector
  rw [Fin.succAbove_of_castSucc_lt]
  · simp [i0]
  · change (0 : ℕ) < 1
    omega
end Auto
