-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.d_goodOfAdm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:38:36.330833+00:00
-- url     : https://prove2.me/submissions/f2267779-ebcd-43da-998b-baf80bad3b39

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution : GoodOfAdm := by
  intro E _ _ _ Wp Wq _ _ _ _ S w v
  have hA := w.2.1.2 v
  refine ⟨?_, ?_, ?_⟩
  · simp only [positionted, List.map_ofFn]
    rw [List.nodup_ofFn]
    intro a b h
    simpa using h
  · intro l hl
    rw [positionted, List.mem_ofFn] at hl
    obtain ⟨a, rfl⟩ := hl
    simp [Complex.conj_ofReal]
  · rw [positionted, List.pairwise_ofFn]
    intro i j hij
    have h0 := hA i j i.isLt j.isLt (Fin.val_ne_of_ne (ne_of_lt hij)) 0 (by norm_num) (by norm_num)
    have h1 := hA j i j.isLt i.isLt (Fin.val_ne_of_ne (ne_of_lt hij).symm) 0 (by norm_num) (by norm_num)
    simp only [Int.cast_zero, add_zero] at h0 h1
    unfold Wd.RegL
    split_ifs
    · intro h
      have h' : ((w.1 v).get i).2 - ((w.1 v).get j).2 = 1 := by
        have := h
        simp only at this
        exact_mod_cast this
      simp only [List.get_eq_getElem] at h'
      rw [h'] at h0
      norm_num at h0
    · intro h
      have h' : ((w.1 v).get j).2 - ((w.1 v).get i).2 = 1 := by
        have := h
        simp only at this
        exact_mod_cast this
      simp only [List.get_eq_getElem] at h'
      rw [h'] at h1
      norm_num at h1
end Formalism.FourierDecayAlt.P.Dx1
