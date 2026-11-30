-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SplitM.measurePreserving_coord_permutation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:54:15.983056+00:00
-- url     : https://prove2.me/submissions/bc1e68b4-3103-44e2-a176-ab173731b69f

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
import Theorems.hex_cb.hex_f7.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_middle_four_swap_measure_preserving
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SplitM
open Formalism.FourierDecayAlt.P.Dx2.Split
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.SplitM
theorem _root_.solution : MeasurePreserving (perm8 (k := k) (j := j) (ρ := ρ)) volume volume := by
  haveI : SigmaFinite (volume : Measure (G.UT j → ℂ)) := inferInstance
  haveI : SigmaFinite (volume : Measure ((G.UT j → ℂ) × (Fin j → ℝ))) := inferInstance
  haveI : SigmaFinite (volume : Measure (U.RC k j ρ)) := inferInstance
  haveI : SigmaFinite (volume : Measure ((Fin (2 * ρ + k + 1) → ℂ) × ((Fin j → ℂ) × ℝ))) := inferInstance
  haveI : SigmaFinite (volume : Measure ((Fin j → ℂ) × ℝ)) := inferInstance
  set μc := (volume : Measure (Fin (2 * ρ + k + 1) → Fin j → ℂ))
  set μq1 := (volume : Measure (G.UT j → ℂ))
  set μq2 := (volume : Measure (Fin j → ℝ))
  set μu := (volume : Measure (G.UT j → ℂ))
  set μU0 := (volume : Measure (Fin j → ℂ))
  set μCL := (volume : Measure (Fin (2 * ρ + k + 1) → ℂ))
  set μQ1L := (volume : Measure (Fin j → ℂ))
  set μQ2L := (volume : Measure ℝ)
  have a1 := measurePreserving_prodAssoc (μU0.prod μCL) μQ1L μQ2L
  have a2 := measurePreserving_prodAssoc μU0 μCL (μQ1L.prod μQ2L)
  have s1 := (MeasurePreserving.id ((μc.prod (μq1.prod μq2)).prod μu)).prod (a2.comp a1)
  have s2 := (MeasurePreserving.id ((μc.prod (μq1.prod μq2)).prod μu)).prod
    (Measure.measurePreserving_swap (μ := μU0) (ν := μCL.prod (μQ1L.prod μQ2L)))
  have s3 := middle_four_swap_measure_preserving (μc.prod (μq1.prod μq2)) μu (μCL.prod (μQ1L.prod μQ2L)) μU0
  have s4 := (MeasurePreserving.id ((μc.prod (μq1.prod μq2)).prod (μCL.prod (μQ1L.prod μQ2L)))).prod
    (Measure.measurePreserving_swap (μ := μu) (ν := μU0))
  have s5 := (middle_four_swap_measure_preserving μc (μq1.prod μq2) μCL (μQ1L.prod μQ2L)).prod (MeasurePreserving.id (μU0.prod μu))
  have s6 := ((MeasurePreserving.id (μc.prod μCL)).prod (middle_four_swap_measure_preserving μq1 μq2 μQ1L μQ2L)).prod
    (MeasurePreserving.id (μU0.prod μu))
  have hall := s6.comp (s5.comp (s4.comp (s3.comp (s2.comp s1))))
  have e : (perm8 (k := k) (j := j) (ρ := ρ)) = _ := funext fun q => rfl
  exact hall
end Formalism.FourierDecayAlt.P.Dx2.SplitM
