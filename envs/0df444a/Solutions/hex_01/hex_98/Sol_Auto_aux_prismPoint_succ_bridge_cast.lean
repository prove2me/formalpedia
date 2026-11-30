-- Prove2me | solution 1 for Auto.aux_prismPoint_succ_bridge_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:06:29.295588+00:00
-- url     : https://prove2.me/submissions/314a760d-b103-4882-9181-36917cea2b5c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_e3.hex_85.Thm_Auto_aux_finCast_succ
public import Theorems.hex_31.hex_6a.Thm_Auto_aux_finCast_succAbove

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) (hk : 1 ≤ k)
    (y : RealVector k × RealVector k) (r0 r1 : ℝ) (x : RealVector (d + 1))
    (h : Fin (k + 1) → Fin 2) (i : Fin (d + 1)) :
    prismPoint (n := k + 1 + d) (k := k + 1) (by omega) (by omega)
      (Fin.lastCases r0 (fun l => y.1 l), Fin.lastCases r1 (fun l => y.2 l))
      (aux_newPrismFiber k d x) h (Fin.cast (by omega) i) =
    prismPoint (n := k + 1 + d) (k := k) hk (by omega) y
      (Fin.cons (if h (Fin.last k) = 0 then r0 else r1) (aux_oldPrismTail k d x))
      (fun l => h l.castSucc) (Fin.cast (by omega) i.succ) := by
  funext j
  by_cases hjk : j.1 < k
  · let jOld : Fin k := ⟨j.1, hjk⟩
    have hjNew : (⟨j.1, by omega⟩ : Fin (k + 1)) = jOld.castSucc := Fin.ext rfl
    unfold prismPoint
    simp only [concatVector]
    rw [dif_pos (by omega), dif_pos hjk]
    change cubeCorner
      (Fin.lastCases r0 (fun l => y.1 l), Fin.lastCases r1 (fun l => y.2 l)) h
        ⟨j.1, by omega⟩ = cubeCorner y (fun l => h l.castSucc) jOld
    rw [hjNew]
    simp [cubeCorner]
  · have hjge : k ≤ j.1 := Nat.le_of_not_gt hjk
    by_cases hjeq : j.1 = k
    · unfold prismPoint
      simp only [concatVector]
      rw [dif_pos (by omega), dif_neg hjk]
      let : NeZero (k + 1 + d - k) := ⟨by omega⟩
      have hjLast : (⟨j.1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
        apply Fin.ext
        simp [hjeq]
      have hjZero : (⟨j.1 - k, by omega⟩ : Fin (k + 1 + d - k)) =
          (0 : Fin (k + 1 + d - k)) := by
        apply Fin.ext
        simp [hjeq]
      rw [hjLast, hjZero]
      have hiOldNe : (Fin.cast (by omega) i.succ : Fin (k + 1 + d - k + 1)) ≠ 0 := by
        intro hi
        have hx := congrArg Fin.val hi
        simp at hx
      unfold eraseVector
      rw [show (Fin.cast (by omega) i.succ : Fin (k + 1 + d - k + 1)).succAbove
          (0 : Fin (k + 1 + d - k)) = 0 from Fin.succAbove_ne_zero_zero hiOldNe]
      simp [cubeCorner]
    · have hjgt : k < j.1 := by omega
      have hjSub : j.1 - k = j.1 - (k + 1) + 1 := by omega
      have hlow : k + 1 + d - k = d + 1 := by omega
      have hnew : k + 1 + d - (k + 1) = d := by omega
      have hnewFiber : k + 1 + d - (k + 1) + 1 = d + 1 := by omega
      let lNew : Fin (k + 1 + d - (k + 1)) := ⟨j.1 - (k + 1), by omega⟩
      let lOld : Fin (k + 1 + d - k) := ⟨j.1 - k, by omega⟩
      unfold prismPoint
      simp only [concatVector]
      rw [dif_neg (by omega), dif_neg hjk]
      change eraseVector (Fin.cast (by omega) i) (aux_newPrismFiber k d x) lNew =
        eraseVector (Fin.cast (by omega) i.succ)
          (Fin.cons (if h (Fin.last k) = 0 then r0 else r1) (aux_oldPrismTail k d x)) lOld
      let l : Fin d := Fin.cast hnew lNew
      let q : Fin (k + 1 + d - k) := Fin.cast hlow.symm (i.succAbove l)
      have hLold : lOld = Fin.cast hlow.symm l.succ := by
        apply Fin.ext
        simp [lOld, l, hjSub]
        rfl
      have hIold : (Fin.cast (by omega) i.succ : Fin (k + 1 + d - k + 1)) =
          Fin.cast (congrArg Nat.succ hlow.symm) i.succ := by
        apply Fin.ext
        simp
      have hAbove :
          (Fin.cast (by omega) i.succ :
              Fin (k + 1 + d - k + 1)).succAbove lOld = q.succ := by
        rw [hIold, hLold, ← aux_finCast_succAbove hlow.symm i.succ l.succ,
          Fin.succ_succAbove_succ]
        exact aux_finCast_succ hlow.symm (i.succAbove l)
      have hLnew : lNew = Fin.cast hnew.symm l := by
        apply Fin.ext
        simp [l]
      have hInew : (Fin.cast (by omega) i : Fin (k + 1 + d - (k + 1) + 1)) =
          Fin.cast hnewFiber.symm i := by
        apply Fin.ext
        simp
      have hNewAbove :
          (Fin.cast (by omega) i : Fin (k + 1 + d - (k + 1) + 1)).succAbove lNew =
            Fin.cast hnewFiber.symm (i.succAbove l) := by
        rw [hInew, hLnew, ← aux_finCast_succAbove hnew.symm i l]
      unfold eraseVector
      rw [hAbove, Fin.cons_succ]
      unfold aux_newPrismFiber aux_oldPrismTail
      rw [hNewAbove]
      congr 1
end Auto
