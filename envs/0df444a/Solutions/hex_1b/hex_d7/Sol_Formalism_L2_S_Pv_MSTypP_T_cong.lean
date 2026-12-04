-- Prove2me | solution 1 for Formalism.L2.S.Pv.MSTypP.T_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:16.866311+00:00
-- url     : https://prove2.me/submissions/3f9c8807-7a4e-408a-aca3-cadb6827b5fe

import Mathlib
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
import Definitions.hex_ec.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSOrdP
import Definitions.hex_83.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolVFinal
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_e5.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedFinal
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_bd.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSTypP
import Theorems.hex_f3.hex_c9.Thm_Formalism_BasicNotions_D7_T_mod_gg
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.MSTypP
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.Carrier.EnergyConst Formalism.L2.SG.Pf.Carrier.EnergyMS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.MSTypP
theorem _root_.solution {D : D7} (u u' : D.what₂.Word) :
    (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Formalism.MainNotions.S.Lat.gS D) ^ 2] := by
  unfold Nat.ModEq Formalism.MainNotions.S.Lat.gS
  rw [D.T_mod_gg u, D.T_mod_gg u']
end Formalism.L2.S.Pv.MSTypP
