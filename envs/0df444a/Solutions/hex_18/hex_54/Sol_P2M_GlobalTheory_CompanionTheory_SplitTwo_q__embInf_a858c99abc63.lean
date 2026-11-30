-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_SplitTwo_q__embInf_a858c99abc63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:43:14.448935+00:00
-- url     : https://prove2.me/submissions/620de2b0-501a-4c9b-a870-0ab4f63e4e22

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_f3.hex_17.Thm_GlobalTheory_CompanionTheory_SplitTwo_map_cV_embInf
import Theorems.hex_8d.hex_1a.Thm_GlobalTheory_CompanionTheory_SplitTwo_map_pFin_embInf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v₁ v₂ : InfinitePlace E)
variable {v₁ v₂}
open Classical
namespace GlobalTheory.CompanionTheory.SplitTwo
theorem _root_.solution (h : v₁ ≠ v₂) {v : InfinitePlace E} (hv : v = v₁ ∨ v = v₂) (y : GL (Fin n) ℂ) :
    GeneralLinearGroup.map (q₃ (qAd h)) (embInf n v y) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  refine Prod.ext ?_ ?_
  · funext w
    have hw : w.1 ≠ v := by
      rcases hv with rfl | rfl
      · exact w.2.1
      · exact w.2.2
    have h₀ := map_cV_embInf v w.1 y
    rw [Pi.mulSingle_eq_of_ne hw] at h₀
    have h₁ := congrArg (fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) i j) h₀
    have h₂ : ((1 : Matrix (Fin n) (Fin n) (Rest v₁ v₂)) i j).1 w = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> rfl
    exact h₁.trans h₂.symm
  · have h₁ := congrArg (fun g : GL (Fin n) (Af E) => (g : Matrix (Fin n) (Fin n) (Af E)) i j)
      (map_pFin_embInf (n := n) v y)
    have h₂ : ((1 : Matrix (Fin n) (Fin n) (Rest v₁ v₂)) i j).2 = (1 : Matrix (Fin n) (Fin n) (Af E)) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> rfl
    exact h₁.trans h₂.symm
end GlobalTheory.CompanionTheory.SplitTwo
