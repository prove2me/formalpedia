-- Prove2me | Definitions.hex_7d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhsWLimOfLeaves
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhsWLimOfLeaves
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:29:36.826932+00:00
-- url     : https://prove2.me/theorems/7dfb4360-b593-5b23-9f2b-1aca8141305d
-- title:
--   Rhs WLim Of Leaves
-- statement:
--   Definitions and structural lemmas for Rhs WLim Of Leaves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RhsWLimOfLeaves.lean

import Mathlib
import Definitions.hex_9f.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWbB
import Definitions.hex_61.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_RhsWLimOf
import Definitions.hex_6c.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_MBaseMem
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_2c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_GaugeExists
import Definitions.hex_f9.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_RhsHaar
import Definitions.hex_76.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ConstTop
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_21.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushE
import Definitions.hex_45.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushH
import Definitions.hex_67.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushM
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_dc.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushL
import Definitions.hex_f6.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushC
import Definitions.hex_78.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushLoc
import Definitions.hex_a7.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PhiDiff
import Definitions.hex_e4.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ChartJac
import Definitions.hex_f3.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_RhsWInvT
import Definitions.hex_46.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_RhsWInvO
import Definitions.hex_29.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryGroupWbDensityChartStatement
import Definitions.hex_3e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HyperboloidInvariantMeasurePolarFormStatement
import Definitions.hex_bd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HyperboloidChartMeasureFormulaStatement
import Definitions.hex_2a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserUnitaryGroupHasGaugeMeasureStatement
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitaryStatement
import Definitions.hex_88.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTubeGaugeMassAsymptoticStatement
import Definitions.hex_d9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HyperboloidInvariantMeasureOrbitRepresentationStatement
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_a4.hex_c4.Thm_GlobalTheory_T_haar_unitaryGroupWb_density_chart
import Theorems.hex_67.hex_5c.Thm_GlobalTheory_T_hyperboloid_chart_measure_formula
import Theorems.hex_3d.hex_10.Thm_GlobalTheory_T_hyperboloid_invariant_measure_orbit_representation
import Theorems.hex_01.hex_62.Thm_GlobalTheory_T_hyperboloid_invariant_measure_polar_form
import Theorems.hex_72.hex_5b.Thm_GlobalTheory_T_stabiliser_unitaryGroup_has_gaugeMeasure
import Theorems.hex_7f.hex_aa.Thm_GlobalTheory_T_stabilizerTube_gaugeMass_asymptotic
import Theorems.hex_c3.hex_d7.Thm_GlobalTheory_T_unitaryGroup_gaugeVolume_in_hermitianUnitary
import Theorems.hex_fb.hex_b4.Thm_PI_RhsWLim_W_RI_rhsWInv_of_hypQ
import Theorems.hex_55.hex_36.Thm_PI_RhsWLim_W_chartJac
import Theorems.hex_31.hex_d4.Thm_PI_RhsWLim_W_coneForm_of
import Theorems.hex_c0.hex_1d.Thm_PI_RhsWLim_W_coneVol
import Theorems.hex_08.hex_92.Thm_PI_RhsWLim_W_constVal_of_orbit
import Theorems.hex_cc.hex_f4.Thm_PI_RhsWLim_W_gaugeExists_of_dens
import Theorems.hex_86.hex_87.Thm_PI_RhsWLim_W_haarUniq
import Theorems.hex_ea.hex_9f.Thm_PI_RhsWLim_W_hermitianDefectAdd
import Theorems.hex_7a.hex_73.Thm_PI_RhsWLim_W_hypInv_of
import Theorems.hex_04.hex_d1.Thm_PI_RhsWLim_W_hypLF
import Theorems.hex_df.hex_ee.Thm_PI_RhsWLim_W_hypLocal_of
import Theorems.hex_5b.hex_7a.Thm_PI_RhsWLim_W_hypTh
import Theorems.hex_87.hex_12.Thm_PI_RhsWLim_W_lebInvB
import Theorems.hex_70.hex_01.Thm_PI_RhsWLim_W_mBaseMem
import Theorems.hex_bc.hex_ee.Thm_PI_RhsWLim_W_opEMeas
import Theorems.hex_0c.hex_35.Thm_PI_RhsWLim_W_orbitPush_of
import Theorems.hex_ae.hex_b9.Thm_PI_RhsWLim_W_rhsHaar_of
import Theorems.hex_80.hex_9b.Thm_PI_RhsWLim_W_rhsWLim_of
import Theorems.hex_d8.hex_75.Thm_PI_RhsWLim_W_tBallMeas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RankOneChart
open PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.RI
theorem rhsWLim_of_leaves (hD : HaarDens) (hQ : HypQ) (hC : HypChart) (hK : GaugeK) (hV : GaugeVolUk)
    (hT : TubeLimK) (hR : OrbRepY) : Formalism.L2.SG.Pf.WB.RhsWLim := by
  have hL : PI.RhsWLim.RhsWLim :=
    rhsWLim_of mBaseMem tBallMeas (gaugeExists_of_dens hD) (rhsHaar_of (rhsWInv_of_hypQ hQ)) haarUniq
      (constVal_of_orbit (orbitPush_of hV hK hT (hypInv_of lebInvB (coneForm_of hypTh coneVol)) hR
        (hypLocal_of chartJac hC hermitianDefectAdd) opEMeas hypLF))
  exact fun k r z z' μW μW' a a' μsec hW => hL k r z z' μW μW' a a' μsec
    ⟨hW.k_pos, hW.z_mem, hW.z'_mem, hW.T_pos, hW.T'_pos, hW.haarW, hW.haarW', hW.a_pos, hW.a'_pos, hW.massW,
      hW.massW', hW.sec⟩
theorem rhsWLim : Formalism.L2.SG.Pf.WB.RhsWLim :=
  rhsWLim_of_leaves GlobalTheory.T.haar_unitaryGroupWb_density_chart GlobalTheory.T.hyperboloid_invariant_measure_polar_form GlobalTheory.T.hyperboloid_chart_measure_formula GlobalTheory.T.stabiliser_unitaryGroup_has_gaugeMeasure GlobalTheory.T.unitaryGroup_gaugeVolume_in_hermitianUnitary GlobalTheory.T.stabilizerTube_gaugeMass_asymptotic GlobalTheory.T.hyperboloid_invariant_measure_orbit_representation
instance : Fact (Formalism.L2.SG.Pf.WB.RhsWLim) := ⟨rhsWLim⟩
end GlobalTheory.RankOneChart


