-- Prove2me | solution 1 for PositivityTheory.KReal.coreLM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:42:02.511395+00:00
-- url     : https://prove2.me/submissions/78894aa9-8825-4210-9422-4c8b764b2b84

import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain
import Definitions.hex_6f.hex_d2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSide
import Definitions.hex_d2.hex_d7.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreComb
import Definitions.hex_55.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreNonv
import Definitions.hex_6c.hex_4c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CorePair
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Theorems.hex_f1.hex_31.Thm_P2M_PositivityTheory_KReal_combV__7292f298bc33
import Theorems.hex_74.hex_f1.Thm_PositivityTheory_KReal_combV
import Theorems.hex_0f.hex_6d.Thm_PositivityTheory_KReal_common_quot
import Theorems.hex_e1.hex_21.Thm_PositivityTheory_KReal_la_eq
import Theorems.hex_f5.hex_25.Thm_PositivityTheory_KReal_nm_facts
import Theorems.hex_e1.hex_f7.Thm_PositivityTheory_KReal_nontrivial_of_pair
import Theorems.hex_b3.hex_a7.Thm_PositivityTheory_KReal_pair_neg
import Theorems.hex_7f.hex_16.Thm_PositivityTheory_KReal_pair_pos
import Theorems.hex_ae.hex_30.Thm_PositivityTheory_KReal_side_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
theorem solution : CoreLM := by
  intro D h
  obtain ⟨hn, hm, e1, e2, hP, hQ, hQ', hP'⟩ := nm_facts h
  have c1 : ((D.κ : ℂ) / 2) = (((D.κ : ℚ) / 2 : ℚ) : ℂ) := by push_cast; rfl
  have c2 : (-((D.κ : ℂ) / 2)) = ((-((D.κ : ℚ) / 2) : ℚ) : ℂ) := by push_cast; rfl
  have n1 : Nontrivial (ThV D) :=
    nontrivial_of_pair _ _ c1 (c1 ▸ pair_pos hP hQ hn hm _ e1 e2)
  have n2 : Nontrivial (ThV' D) :=
    nontrivial_of_pair _ _ c2 (c2 ▸ pair_neg hQ' hP' hn hm _ (by linarith) (by linarith))
  have s1 := side_of ((D.κ : ℂ) / 2) 0 _ 0 c1 (by simp) _ (combV h) n1
  have s2 := side_of (-((D.κ : ℂ) / 2)) ((D.κ : ℂ) / 2) _ _ c2 c1 _ (combV' h) n2
  rw [la_eq h] at s2
  obtain ⟨Pi, i1, i2, act, π, π', h1, h2, h3, h4, h5, h6⟩ := common_quot _ _ _ _ _ s1 s2
  refine ⟨Pi, i1, i2, act, π, π', h1, h2, fun W x => ?_, fun W x => h4 W x, h5, h6⟩
  rw [← h3 W x]
  congr 1
  simp [thAct, opV]
