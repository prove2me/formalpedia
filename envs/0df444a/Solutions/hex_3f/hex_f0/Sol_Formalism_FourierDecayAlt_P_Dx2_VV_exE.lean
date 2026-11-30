-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.VV.exE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:40:52.009299+00:00
-- url     : https://prove2.me/submissions/6ea452a0-51e3-407c-acc8-9d12ba2adb8d

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_3d.hex_80.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_cast_or_last
import Theorems.hex_a5.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_ptMatN_mono
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_Dx2_det_monomialMatrix_last
import Theorems.hex_c1.hex_5f.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_VV_caseA__3df16fbb6e5e
import Theorems.hex_da.hex_18.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_VV_caseB__bef37d9eb496
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.VV
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
namespace Formalism.FourierDecayAlt.P.Dx2.VV
theorem _root_.solution (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (hbase : Formalism.FourierDecayAlt.D.IsBaseFrame S ν' m₀) (p : C.LPt)
    (hp : Formalism.FourierDecayAlt.D.IsLocPt p (r + 1)) (hG : 0 < Formalism.FourierDecayAlt.D.ptG (Tz k r S.z * Tz k r S.z') r p) :
    ∃ σ : B.Mat k r, m₀ * σ ∈ B.GV k r ∧ Zhat k r S.z S.z' (m₀ * σ) = Formalism.FourierDecayAlt.D.ptMatN p (r + 1) ∧
      Formalism.FourierDecayAlt.D.IsDFrame S ν' m₀ (m₀ * σ) ∧ σ ∈ UH (Hpk k r) ∧
      (∀ x, inWb k r x → herm (Hpk k r) x S.z' = 0 → herm (Hpk k r) x ν' = 0 → σ *ᵥ x = x) ∧
      (∀ g ∈ UH (Hpk k r), (∀ a : Fin r, g *ᵥ ee k r a = ee k r a ∧ g *ᵥ es k r a = es k r a) →
        g *ᵥ S.z' = S.z' → g *ᵥ ν' = ν' → σ * g = g * σ) := by
  obtain ⟨π, d0, hd0, hP⟩ := Formalism.FourierDecayAlt.P.Dx2.ptMatN_mono p (r + 1) hp.2 hp.1
  by_cases hB : π (Fin.last r) = Fin.last r
  · have hsub : Formalism.FourierDecayAlt.D.ptMatN p r = (C2.monoP π d0).submatrix Fin.castSucc Fin.castSucc := by
      rw [← hP]; ext a b; rfl
    have hG' : Tz k r S.z * Tz k r S.z' < Complex.normSq (d0 (Fin.last r)) := by
      unfold Formalism.FourierDecayAlt.D.ptG at hG
      rw [hP, hsub, Formalism.FourierDecayAlt.P.Dx2.det_monomialMatrix_last π d0 hB, Complex.normSq_mul] at hG
      have h : 0 < Complex.normSq ((C2.monoP π d0).submatrix Fin.castSucc Fin.castSucc).det *
          (Complex.normSq (d0 (Fin.last r)) - Tz k r S.z * Tz k r S.z') := by linarith
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h1 | h1
      · linarith [h1.2]
      · exact absurd h1.1 (not_lt.2 (Complex.normSq_nonneg _))
    obtain ⟨σ, h1, h2, h3, h4, h5, h6⟩ := caseB' S ν' m₀ hbase π d0 hd0 hB hG'
    exact ⟨σ, h1, h2.trans hP.symm, h3, h4, h5, h6⟩
  · obtain ⟨a0, ha⟩ := (cast_or_last (π (Fin.last r))).resolve_left hB
    have hbl : π.symm (Fin.last r) ≠ Fin.last r := by
      intro h; apply hB; conv_lhs => rw [← h]; rw [π.apply_symm_apply]
    obtain ⟨b0, hb0⟩ := (cast_or_last (π.symm (Fin.last r))).resolve_left hbl
    have hb : π b0.castSucc = Fin.last r := by rw [← hb0, π.apply_symm_apply]
    obtain ⟨σ, h1, h2, h3, h4, h5, h6⟩ := caseA' S ν' m₀ hbase π d0 hd0 a0 b0 ha hb
    exact ⟨σ, h1, h2.trans hP.symm, h3, h4, h5, h6⟩
end Formalism.FourierDecayAlt.P.Dx2.VV
