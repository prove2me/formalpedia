-- Prove2me | solution 1 for ColomboGeneralK2.Odd.columnGap_plucker_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:22.19056+00:00
-- url     : https://prove2.me/submissions/20e82b87-e846-4d56-8a00-e3077d4a6a73

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_7a.hex_a8.Thm_ColomboGeneralK2_Odd_dropFirst_insertGap_dispersion_lt
import Theorems.hex_b0.hex_95.Thm_ColomboGeneralK2_Odd_dropLast_insertGap_dispersion_lt
import Theorems.hex_df.hex_f1.Thm_ColomboGeneralK2_Odd_natural_plucker_target_pos
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_84.hex_36.Thm_ColomboGeneralK2_OddPlucker_natural_plucker_target_pos
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_2e.hex_f1.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_erase
import Theorems.hex_a2.hex_69.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_zero_of_not_diagonalSupported
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat))
    (hDsup : DiagonalSupported S
      ((OddPlucker.middleEmb n).comp rows)
      ((OddPlucker.commonColEmb (gapSlot i)).comp
        (insertGapOrderEmb cols i hgap)))
    (hdenSup : DiagonalSupported S
      ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.interiorEmb n).comp
        (insertGapOrderEmb cols i hgap)))
    (hsmallSup : DiagonalSupported S
      ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.smallJOneEmb (gapSlot i) (by
        change (i : Nat) + 1 < n + 2
        omega)).comp (insertGapOrderEmb cols i hgap)))
    (hbigSup : DiagonalSupported S rows
      ((Fin.succOrderEmb (n + 2)).comp
        (insertGapOrderEmb cols i hgap)))
    (hcrossSmallSup : DiagonalSupported S
      ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.smallJLastEmb (gapSlot i)).comp
        (insertGapOrderEmb cols i hgap)))
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols)
    (hSame : ∀ (subCols : Fin (n + 2) ↪o Fin c),
      embeddingDispersion subCols < embeddingDispersion cols →
      DiagonalSupported S rows subCols →
        0 < matrixMinor A rows subCols) :
    0 < matrixMinor A rows cols := by
  let p : Fin (n + 3) := gapSlot i
  let full : Fin (n + 3) ↪o Fin c := insertGapOrderEmb cols i hgap
  let X : Matrix (Fin (n + 2)) (Fin (n + 3)) ℝ := A.submatrix rows full
  have hp0 : (0 : Fin (n + 3)) < p := by
    change 0 < (i : Nat) + 1
    omega
  have hpLast : p < Fin.last (n + 2) := by
    change (i : Nat) + 1 < n + 2
    omega
  have hDpos : 0 < (X.submatrix (OddPlucker.middleEmb n)
      (OddPlucker.commonColEmb p)).det := by
    simpa [X, p, full, matrixMinor, Matrix.submatrix_submatrix] using
      hLower n (by omega) _ _ hDsup
  have hden : 0 < OddPlucker.denMinor X := by
    simpa [OddPlucker.denMinor, X, p, full, matrixMinor,
      Matrix.submatrix_submatrix] using
      hLower (n + 1) (by omega) _ _ hdenSup
  have hsmall : 0 < OddPlucker.smallJOneMinor X p hpLast := by
    simpa [OddPlucker.smallJOneMinor, X, p, full, matrixMinor,
      Matrix.submatrix_submatrix] using
      hLower (n + 1) (by omega) _ _ hsmallSup
  have hbig : 0 < OddPlucker.bigPJLastMinor X := by
    simpa [OddPlucker.bigPJLastMinor, X, full, matrixMinor,
      Matrix.submatrix_submatrix] using
      hSame ((Fin.succOrderEmb (n + 2)).comp full)
        (by simpa [full] using
          dropFirst_insertGap_dispersion_lt cols i hgap) hbigSup
  have hcrossSmall : 0 ≤ OddPlucker.smallJLastMinor X p := by
    have hpos : 0 < OddPlucker.smallJLastMinor X p := by
      simpa [OddPlucker.smallJLastMinor, X, p, full, matrixMinor,
        Matrix.submatrix_submatrix] using
        hLower (n + 1) (by omega) _ _ hcrossSmallSup
    exact hpos.le
  have hcrossBig : 0 ≤ OddPlucker.bigJOnePMinor X := by
    let crossCols : Fin (n + 2) ↪o Fin c :=
      (Fin.castAddOrderEmb 1).comp full
    by_cases hs : DiagonalSupported S rows crossCols
    · have hpos : 0 < matrixMinor A rows crossCols :=
        hSame crossCols (by
          simpa [crossCols, full] using
            dropLast_insertGap_dispersion_lt cols i hgap) hs
      have hpre : (⇑(OddPlucker.prefixEmb n) : Fin (n + 2) → Fin (n + 3)) =
          ⇑(Fin.castAddOrderEmb 1) := by
        funext t; rfl
      simpa [OddPlucker.bigJOnePMinor, X, crossCols, full, matrixMinor,
        Matrix.submatrix_submatrix, hpre] using hpos.le
    · have hz := matrixMinor_eq_zero_of_not_diagonalSupported S rows crossCols hs
      change 0 ≤ matrixMinor A rows ((OddPlucker.prefixEmb n).comp full)
      have heq : (OddPlucker.prefixEmb n).comp full = crossCols := by
        rfl
      rw [heq, hz]
  have htarget : 0 < OddPlucker.targetMinor X p :=
    OddPlucker.natural_plucker_target_pos X p hp0 hpLast hDpos.ne'
      hden hsmall hbig hcrossSmall hcrossBig
  change 0 < matrixMinor A rows ((gapSlot i).succAboveOrderEmb.comp full) at htarget
  rw [show (gapSlot i).succAboveOrderEmb.comp full = cols by
    simpa [full] using insertGapOrderEmb_erase cols i hgap] at htarget
  exact htarget
end ColomboGeneralK2.Odd
