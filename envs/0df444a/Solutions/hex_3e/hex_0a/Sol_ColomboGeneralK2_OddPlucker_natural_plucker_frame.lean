-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.natural_plucker_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:15.326847+00:00
-- url     : https://prove2.me/submissions/76295019-173f-4ed8-bc31-8f01519a1b1c

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_f2.hex_3b.Thm_ColomboGeneralK2_OddPlucker_plucker_frame_field
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_89.hex_56.Thm_ColomboGeneralK2_OddPlucker_sign_qRow
import Theorems.hex_47.hex_db.Thm_ColomboGeneralK2_OddPlucker_sign_qDen
import Theorems.hex_08.hex_06.Thm_ColomboGeneralK2_OddPlucker_sign_qLastSmall
import Theorems.hex_80.hex_da.Thm_ColomboGeneralK2_OddPlucker_sign_qBigPJLast
import Theorems.hex_d5.hex_e3.Thm_ColomboGeneralK2_OddPlucker_sign_qBigJOneP
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_cb.hex_ff.Thm_ColomboGeneralK2_OddPlucker_pairRowFrameIndex_equiv
import Theorems.hex_a2.hex_19.Thm_ColomboGeneralK2_OddPlucker_pairTargetColFrameIndex_equiv
import Theorems.hex_18.hex_c2.Thm_ColomboGeneralK2_OddPlucker_pairPJLastColFrameIndex_equiv
import Theorems.hex_6f.hex_3a.Thm_ColomboGeneralK2_OddPlucker_pairJOnePColFrameIndex_equiv
import Theorems.hex_bc.hex_a3.Thm_ColomboGeneralK2_OddPlucker_singleRowFrameIndex_equiv
import Theorems.hex_3f.hex_ce.Thm_ColomboGeneralK2_OddPlucker_singleDenColFrameIndex_equiv
import Theorems.hex_b4.hex_be.Thm_ColomboGeneralK2_OddPlucker_singleJOneColFrameIndex_equiv
import Theorems.hex_08.hex_dd.Thm_ColomboGeneralK2_OddPlucker_singleJLastColFrameIndex_equiv
import Theorems.hex_4d.hex_a3.Thm_ColomboGeneralK2_OddPlucker_det_perm_perm
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 1000000
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat}
    {K : Type*} [Field K] (X : Matrix (Fin (n + 2)) (Fin (n + 3)) K)
    (p : Fin (n + 3)) (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2))
    (hD : (X.submatrix (middleEmb n) (commonColEmb p)).det ≠ 0) :
    denMinor X * targetMinor X p =
      smallJOneMinor X p hpLast * bigPJLastMinor X +
        smallJLastMinor X p * bigJOnePMinor X := by
  let A : Matrix (Fin 2) (Fin 3) K := X.submatrix (rowSpecial n) (colSpecial p)
  let B : Matrix (Fin 2) (Fin n) K := X.submatrix (rowSpecial n) (commonColEmb p)
  let C : Matrix (Fin n) (Fin 3) K := X.submatrix (middleEmb n) (colSpecial p)
  let D : Matrix (Fin n) (Fin n) K := X.submatrix (middleEmb n) (commonColEmb p)
  have hD' : D.det ≠ 0 := by simpa [D] using hD
  have hmain := plucker_frame_field A B C D hD'
  have hframeTarget : pairFrame A B C D 0 2 =
      X.submatrix (pairRowFrameIndex n) (pairTargetColFrameIndex p) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u <;> fin_cases v <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, pairFrame, pairSelection, pairRowFrameIndex,
          pairTargetColFrameIndex, rowSpecial, colSpecial] <;> rfl
    · fin_cases u <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, pairFrame, pairSelection, pairRowFrameIndex,
          pairTargetColFrameIndex, rowSpecial, commonColEmb]
    · fin_cases v <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, pairFrame, pairSelection, pairRowFrameIndex,
          pairTargetColFrameIndex, colSpecial, middleEmb]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, pairFrame, pairRowFrameIndex, pairTargetColFrameIndex]
  have htargetMatrix :
      (pairFrame A B C D 0 2).submatrix (pairSumEquiv n).symm (pairSumEquiv n).symm =
        (X.submatrix id p.succAboveOrderEmb).submatrix (qRow n) (qRow n) := by
    rw [hframeTarget]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    rw [pairRowFrameIndex_equiv, pairTargetColFrameIndex_equiv p hp0 hpLast]
  have hframeDen : singletonFrame A B C D 1 =
      X.submatrix (singleRowFrameIndex n) (singleDenColFrameIndex p) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u
      fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, singletonFrame, singleRowFrameIndex, singleDenColFrameIndex,
        rowSpecial, colSpecial]
    · fin_cases u
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, singletonFrame, singleRowFrameIndex, singleDenColFrameIndex,
        rowSpecial, commonColEmb]
    · fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, singletonFrame, singleRowFrameIndex, singleDenColFrameIndex,
        colSpecial, middleEmb]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, singletonFrame, singleRowFrameIndex, singleDenColFrameIndex]
  have hdenMatrix :
      (singletonFrame A B C D 1).submatrix
          (singleSumEquiv n).symm (singleSumEquiv n).symm =
        (X.submatrix (topEmb n) (interiorEmb n)).submatrix id
          (qDen p hp0 hpLast) := by
    rw [hframeDen]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    rw [singleRowFrameIndex_equiv, singleDenColFrameIndex_equiv p hp0 hpLast]
  have hdenDet : (singletonFrame A B C D 1).det =
      ((qDen p hp0 hpLast).sign : K) * denMinor X := by
    rw [← Matrix.det_submatrix_equiv_self (singleSumEquiv n).symm,
      hdenMatrix, Matrix.det_permute']
    rfl
  have htargetDet : (pairFrame A B C D 0 2).det = targetMinor X p := by
    rw [← Matrix.det_submatrix_equiv_self (pairSumEquiv n).symm,
      htargetMatrix, det_perm_perm, sign_qRow]
    simp
    change (-1 : K) ^ n * (-1 : K) ^ n *
      (X.submatrix id p.succAboveOrderEmb).det = targetMinor X p
    rw [← mul_pow]
    simp [targetMinor]
  have hframeSmallJOne : singletonFrame A B C D 0 =
      X.submatrix (singleRowFrameIndex n) (singleJOneColFrameIndex p) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u
      fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, singletonFrame, singleRowFrameIndex, singleJOneColFrameIndex,
        rowSpecial, colSpecial]
    · fin_cases u
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, singletonFrame, singleRowFrameIndex, singleJOneColFrameIndex,
        rowSpecial, commonColEmb]
    · fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, singletonFrame, singleRowFrameIndex, singleJOneColFrameIndex,
        colSpecial, middleEmb]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, singletonFrame, singleRowFrameIndex, singleJOneColFrameIndex]
  have hsmallJOneMatrix :
      (singletonFrame A B C D 0).submatrix
          (singleSumEquiv n).symm (singleSumEquiv n).symm =
        X.submatrix (topEmb n) (smallJOneEmb p hpLast) := by
    rw [hframeSmallJOne]
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [singleRowFrameIndex_equiv,
      singleJOneColFrameIndex_equiv p hp0 hpLast]
  have hsmallJOneDet : (singletonFrame A B C D 0).det =
      smallJOneMinor X p hpLast := by
    rw [← Matrix.det_submatrix_equiv_self (singleSumEquiv n).symm,
      hsmallJOneMatrix]
    rfl
  have hframeSmallJLast : singletonFrame A B C D 2 =
      X.submatrix (singleRowFrameIndex n) (singleJLastColFrameIndex p) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u
      fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, singletonFrame, singleRowFrameIndex, singleJLastColFrameIndex,
        rowSpecial, colSpecial]
    · fin_cases u
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, singletonFrame, singleRowFrameIndex, singleJLastColFrameIndex,
        rowSpecial, commonColEmb]
    · fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, singletonFrame, singleRowFrameIndex, singleJLastColFrameIndex,
        colSpecial, middleEmb]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, singletonFrame, singleRowFrameIndex, singleJLastColFrameIndex]
  have hsmallJLastMatrix :
      (singletonFrame A B C D 2).submatrix
          (singleSumEquiv n).symm (singleSumEquiv n).symm =
        (X.submatrix (topEmb n) (smallJLastEmb p)).submatrix id (qLastSmall n) := by
    rw [hframeSmallJLast]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    rw [singleRowFrameIndex_equiv,
      singleJLastColFrameIndex_equiv p hpLast]
  have hsmallJLastDet : (singletonFrame A B C D 2).det =
      ((qLastSmall n).sign : K) * smallJLastMinor X p := by
    rw [← Matrix.det_submatrix_equiv_self (singleSumEquiv n).symm,
      hsmallJLastMatrix, Matrix.det_permute']
    rfl
  have hframeBigPJLast : pairFrame A B C D 1 2 =
      X.submatrix (pairRowFrameIndex n) (pairPJLastColFrameIndex p) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u <;> fin_cases v <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, pairFrame, pairSelection, pairRowFrameIndex,
          pairPJLastColFrameIndex, rowSpecial, colSpecial] <;> rfl
    · fin_cases u <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, pairFrame, pairSelection, pairRowFrameIndex,
          pairPJLastColFrameIndex, rowSpecial, commonColEmb]
    · fin_cases v <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, pairFrame, pairSelection, pairRowFrameIndex,
          pairPJLastColFrameIndex, colSpecial, middleEmb]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, pairFrame, pairRowFrameIndex, pairPJLastColFrameIndex]
  have hbigPJLastMatrix :
      (pairFrame A B C D 1 2).submatrix (pairSumEquiv n).symm (pairSumEquiv n).symm =
        (X.submatrix id (Fin.succOrderEmb (n + 2))).submatrix
          (qRow n) (qBigPJLast p hp0) := by
    rw [hframeBigPJLast]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    rw [pairRowFrameIndex_equiv, pairPJLastColFrameIndex_equiv p hp0 hpLast]
  have hbigPJLastDet : (pairFrame A B C D 1 2).det =
      ((qRow n).sign : K) * ((qBigPJLast p hp0).sign : K) * bigPJLastMinor X := by
    rw [← Matrix.det_submatrix_equiv_self (pairSumEquiv n).symm,
      hbigPJLastMatrix, det_perm_perm]
    rfl
  have hframeBigJOneP : pairFrame A B C D 0 1 =
      X.submatrix (pairRowFrameIndex n) (pairJOnePColFrameIndex p) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u <;> fin_cases v <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, pairFrame, pairSelection, pairRowFrameIndex,
          pairJOnePColFrameIndex, rowSpecial, colSpecial] <;> rfl
    · fin_cases u <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, pairFrame, pairSelection, pairRowFrameIndex,
          pairJOnePColFrameIndex, rowSpecial, commonColEmb]
    · fin_cases v <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, pairFrame, pairSelection, pairRowFrameIndex,
          pairJOnePColFrameIndex, colSpecial, middleEmb]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, pairFrame, pairRowFrameIndex, pairJOnePColFrameIndex]
  have hbigJOnePMatrix :
      (pairFrame A B C D 0 1).submatrix (pairSumEquiv n).symm (pairSumEquiv n).symm =
        (X.submatrix id (prefixEmb n)).submatrix (qRow n) (qBigJOneP p hpLast) := by
    rw [hframeBigJOneP]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    rw [pairRowFrameIndex_equiv,
      pairJOnePColFrameIndex_equiv p hp0 hpLast]
  have hbigJOnePDet : (pairFrame A B C D 0 1).det =
      ((qRow n).sign : K) * ((qBigJOneP p hpLast).sign : K) * bigJOnePMinor X := by
    rw [← Matrix.det_submatrix_equiv_self (pairSumEquiv n).symm,
      hbigJOnePMatrix, det_perm_perm]
    rfl
  let s : K := (-1 : K) ^ ((p : Nat) - 1)
  let t : K := (-1 : K) ^ n
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : t * t = 1 := by
    dsimp [t]
    rw [← mul_pow]
    norm_num
  have hdenDet' : (singletonFrame A B C D 1).det = s * denMinor X := by
    simpa [s, sign_qDen p hp0 hpLast] using hdenDet
  have hsmallJLastDet' : (singletonFrame A B C D 2).det =
      t * smallJLastMinor X p := by
    simpa [t, sign_qLastSmall n] using hsmallJLastDet
  have hbigPJLastDet' : (pairFrame A B C D 1 2).det = s * bigPJLastMinor X := by
    calc
      (pairFrame A B C D 1 2).det = t * (s * t) * bigPJLastMinor X := by
        simpa [s, t, sign_qRow n, sign_qBigPJLast p hp0] using hbigPJLastDet
      _ = s * (t * t) * bigPJLastMinor X := by ring
      _ = s * bigPJLastMinor X := by rw [ht]; ring
  have hbigJOnePDet' : (pairFrame A B C D 0 1).det =
      t * s * bigJOnePMinor X := by
    simpa [s, t, sign_qRow n, sign_qBigJOneP p hp0 hpLast] using hbigJOnePDet
  rw [hdenDet', htargetDet, hsmallJOneDet, hbigPJLastDet',
    hsmallJLastDet', hbigJOnePDet'] at hmain
  apply mul_left_cancel₀ hs
  calc
    s * (denMinor X * targetMinor X p) =
        (s * denMinor X) * targetMinor X p := by ring
    _ = smallJOneMinor X p hpLast * (s * bigPJLastMinor X) +
        (t * smallJLastMinor X p) * (t * s * bigJOnePMinor X) := hmain
    _ = s * (smallJOneMinor X p hpLast * bigPJLastMinor X) +
        (t * t) * s * (smallJLastMinor X p * bigJOnePMinor X) := by ring
    _ = s * (smallJOneMinor X p hpLast * bigPJLastMinor X +
        smallJLastMinor X p * bigJOnePMinor X) := by
      rw [ht]
      ring
end ColomboGeneralK2.OddPlucker
