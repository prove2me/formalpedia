-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.d_lemmaEOfRR0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:38:41.428593+00:00
-- url     : https://prove2.me/submissions/32e84fda-87a6-4aac-b6b3-2f39bf4ebde7

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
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
theorem _root_.solution : LemmaEOfRR0 := by
  intro hLZ hGood E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ jv hB hU hL w v
  have hpd := (hB.2 v).1
  set Γ := GamLev S.G.k S.G.r (kapG S.g (S6.rd E)) (deG S.g (S6.rd E)) 0 with hΓ
  have key := (hL w v).const_mul (((1 / Γ : ℝ)) : ℂ)
  have hval : (((1 / Γ : ℝ)) : ℂ) * ((S.sizeAt v (w.1 v) * jv v : ℝ) : ℂ) =
      ((S.sizeAt v (w.1 v) * (jv v / Γ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hpd]
  simp only [componentFamilySetting_ofSetting, bSt, toStd, List.map_nil, List.prod_nil]
  rw [hLZ _ _ _ _ _ _ _ _ _ _ _ (hU v ε hε) (hGood _ _ _ S w v)]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.Dx1
