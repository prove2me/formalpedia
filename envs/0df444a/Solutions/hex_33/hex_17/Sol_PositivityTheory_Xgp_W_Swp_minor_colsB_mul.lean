-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.minor_colsB_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:54.274882+00:00
-- url     : https://prove2.me/submissions/a9135f1b-e2ef-4bf7-8388-e3ab9adb9fcf

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_8d.hex_e6.Thm_PositivityTheory_Xgp_W_Swp_ca_mem
import Theorems.hex_1c.hex_76.Thm_PositivityTheory_Xgp_W_Swp_le_ca
import Theorems.hex_84.hex_ab.Thm_PositivityTheory_Xgp_W_Swp_lt_cb
import Theorems.hex_b7.hex_64.Thm_PositivityTheory_Xgp_W_Swp_same
import Theorems.hex_b7.hex_39.Thm_PositivityTheory_Xgp_W_Swp_minor_colsB
import Theorems.hex_66.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minors_main
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_44.hex_62.Thm_PositivityTheory_Xgp_W_IsPt_le
import Theorems.hex_9e.hex_d5.Thm_PositivityTheory_Xgp_W_minor_congr_cols
import Theorems.hex_1a.hex_65.Thm_PositivityTheory_Xgp_W_minor_updateCol_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
open PositivityTheory.Xgp.W.Swp
variable {a b ca cb : Fin N} (s : Swp N j a b ca cb)
include s
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgp.W.Swp
theorem _root_.solution (g : Matrix (Fin N) (Fin N) R) {bb : Matrix (Fin N) (Fin N) R} (hbb : IsBlockDiag j bb)
    (hbt : bb.BlockTriangular id) (I : Finset (Fin N)) :
    minorIJ (g * bb) I (colsB N j a ca cb) = (∏ c ∈ (stepCols N j a).erase ca, bb c c) *
      (bb cb cb * minorIJ g I (colsB N j a ca cb) + bb ca cb * minorIJ g I (stepCols N j a)) := by
  let g' := g.updateCol ca (bb cb cb • (fun r => g r cb) + bb ca cb • fun r => g r ca)
  let b' := bb.updateCol ca fun k => if k < ca then bb k cb else if k = ca then 1 else 0
  have hb' : IsBlockDiag j b' := fun r c h => by
    simp only [b', updateCol_apply]
    split_ifs with e e' e''
    · exact hbb r cb fun e' => h (by rw [e]; exact e'.trans s.same.symm)
    · exact absurd (by rw [e, e'']) h
    · rfl
    · exact hbb r c h
  have hb't : b'.BlockTriangular id := fun r c h => by
    have h' : c < r := h
    simp only [b', updateCol_apply]
    split_ifs with e e' e''
    · exact absurd (e ▸ h') (not_lt.2 e'.le)
    · exact absurd (by rw [e, e'']) h'.ne
    · rfl
    · exact hbt h
  have e1 : minorIJ (g * bb) I (colsB N j a ca cb) = minorIJ (g' * b') I (stepCols N j a) := by
    rw [s.minor_colsB]
    refine minor_congr_cols _ _ fun r c hc => ?_
    rw [updateCol_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    split_ifs with e
    · have h1 : ∀ k, g r k * bb k cb = (if k < ca then g r k * bb k cb else 0) +
          ((if k = cb then g r cb * bb cb cb else 0) + if k = ca then g r ca * bb ca cb else 0) := fun k => by
        have h2 := s.hcb
        rcases lt_trichotomy k ca with l | l | l
        · rw [if_pos l, if_neg (l.trans s.lt_cb).ne, if_neg l.ne]; ring
        · rw [if_neg (l ▸ lt_irrefl _), if_neg (l ▸ s.lt_cb.ne), if_pos l, l]; ring
        · rw [if_neg (not_lt.2 l.le), if_neg l.ne']
          by_cases e : k = cb
          · rw [if_pos e, e]; ring
          · have : cb < k := by
              have h3 : (ca : ℕ) < k := l
              have h4 : (k : ℕ) ≠ cb := fun h => e (Fin.ext h)
              show (cb : ℕ) < k
              omega
            rw [if_neg e, hbt this]; ring
      have h2 : ∀ k, g' r k * b' k c = (if k < ca then g r k * bb k cb else 0) +
          if k = ca then g r cb * bb cb cb + g r ca * bb ca cb else 0 := fun k => by
        simp only [g', b', updateCol_apply, if_pos e]
        rcases lt_trichotomy k ca with l | l | l
        · simp [l, l.ne]
        · simp [l]; ring
        · simp [not_lt.2 l.le, l.ne']
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_congr rfl fun k _ => h2 k]
      simp [Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g', b', updateCol_apply, if_neg e]
      split_ifs with e'
      · rw [e', hbt (lt_of_le_of_ne (s.le_ca c hc) e), mul_zero, mul_zero]
      · rfl
  rw [e1, (minors_main R N j a s.hj).2.2.1 _ _ I hb' hb't, minor_updateCol_lin _ _ _ s.ca_mem, ← s.minor_colsB,
    updateCol_eq_self, ← Finset.mul_prod_erase _ _ s.ca_mem, mul_comm]
  have h3 : b' ca ca = 1 := by simp [b']
  rw [h3, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun c hc => by simp only [b', updateCol_apply, if_neg (Finset.ne_of_mem_erase hc)]
end PositivityTheory.Xgp.W.Swp
