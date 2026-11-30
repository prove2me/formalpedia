-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GV.gauge_measure_ball_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:53:16.271179+00:00
-- url     : https://prove2.me/submissions/3e8bfe26-448a-4dea-b2c6-1513f9e4e8c8

import Mathlib
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_7c.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVolMt
import Theorems.hex_89.hex_f9.Thm_Formalism_L2_SG_Pf_GV_cont_phi
import Theorems.hex_c3.hex_03.Thm_Formalism_L2_SG_Pf_GV_phi_preimage
import Theorems.hex_0a.hex_d0.Thm_Formalism_L2_SG_Pf_GV_vol_ball_eq
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ee.hex_8c.Thm_Formalism_L2_SG_Pf_BH_measurableSet_expBall
import Theorems.hex_f5.hex_37.Thm_Formalism_L2_SG_Pf_GV_gaugeVolU
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution : Tendsto (fun ρ : ℝ => (nu0 k r (expBall (k := k) (r := r) (SW k r) ρ)).toReal /
    (volume (Metric.ball (0 : ↥(lieE (SW k r))) ρ)).toReal) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hdens, hpos⟩ := (gaugeVolU k).1
  have heq : ∀ ρ : ℝ, 0 < ρ → (nu0 k r (expBall (k := k) (r := r) (SW k r) ρ)).toReal /
      (volume (Metric.ball (0 : ↥(lieE (SW k r))) ρ)).toReal =
      (Gauge.gaugeU (εT k))⁻¹ * Gauge.ratioAt (εT k) ρ := by
    intro ρ hρ
    rw [nu0, Measure.map_apply cont_phi.measurable (Formalism.L2.SG.Pf.BH.measurableSet_expBall _ ρ hρ),
      phi_preimage, vol_ball_eq, Gauge.muGauge, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), Gauge.ratioAt, mul_div_assoc]
  have hlim : Tendsto (fun ρ => (Gauge.gaugeU (εT k))⁻¹ * Gauge.ratioAt (εT k) ρ) (𝓝[>] 0)
      (𝓝 ((Gauge.gaugeU (εT k))⁻¹ * Gauge.gaugeU (εT k))) := tendsto_const_nhds.mul hdens
  rw [inv_mul_cancel₀ hpos.ne'] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun ρ hρ => (heq ρ hρ).symm)
end Formalism.L2.SG.Pf.GV
