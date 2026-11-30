-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_update_rsmul_627ec4f734bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:19:01.841833+00:00
-- url     : https://prove2.me/submissions/1de1bae7-92b9-4d01-907e-b0a37bfecda6

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_4a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
import Definitions.hex_5c.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEScale
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_AnForm_M_maMeasureMono
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_da.hex_6f.Thm_ReciprocityTheory_AnForm_M_st_mInt_congr_phi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh mInt maMeasure isPotentialAdd
  isPotentialRsmul isPotential_ofFun isPshAdd isPshRsmul maMeasureMono maMeasure_thm mIntegrableCont
  mIntSymm mIntRsmul st_mInt_congr_phi)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (c : ℝ)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (j : Fin e) (g : X → ℝ) :
    mInt A (Function.update Φ j ((Φ j).rsmul c)) g = c * mInt A Φ g := by
  obtain _ | n := e
  · exact j.elim0
  set q := Φ ∘ Equiv.swap 0 j with hq
  have h1 : Function.update Φ j ((Φ j).rsmul c) ∘ Equiv.swap 0 j =
      Fin.cons ((q 0).rsmul c) (Fin.tail q) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hq]
    · have hne : Equiv.swap 0 j i.succ ≠ j := by
        intro h
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact Fin.succ_ne_zero _ h
      simp only [Function.comp_apply, Fin.cons_succ, Fin.tail, hq, Function.update_of_ne hne]
  calc mInt A (Function.update Φ j ((Φ j).rsmul c)) g
      = mInt A (Function.update Φ j ((Φ j).rsmul c) ∘ Equiv.swap 0 j) g := (mIntSymm A _ _ g).symm
    _ = mInt A (Fin.cons ((q 0).rsmul c) (Fin.tail q)) g := by rw [h1]
    _ = c * mInt A (Fin.cons (q 0) (Fin.tail q)) g :=
        mIntRsmul A c _ _ (hΦ _) (fun i => hΦ _) g
    _ = c * mInt A Φ g := by rw [Fin.cons_self_tail, hq, mIntSymm]
end GroundTheory.Heights₂.Heights.AnalyticLimit
