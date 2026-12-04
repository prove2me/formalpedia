-- Prove2me | solution 1 for GlobalTheory.OrbQuotProd.continuous_rankOneOperator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:46.32633+00:00
-- url     : https://prove2.me/submissions/a742f675-bafd-4032-9da8-b4cca0c96d89

import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotentStatement
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariantStatement
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealOrbitalIntegralHsNormEqProdLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.OrbQuotProd
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
namespace GlobalTheory.OrbQuotProd
theorem _root_.solution {Y V V' : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] {f : Y → V} {g : Y → V'} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun y => Formalism.L2.SG.TermOp.rk1 (f y) (g y) := by
  unfold Formalism.L2.SG.TermOp.rk1
  have h1 : Continuous fun y => innerSL ℂ (g y) := (innerSL ℂ).continuous.comp hg
  exact ((ContinuousLinearMap.smulRightL ℂ V' V).continuous.comp h1).clm_apply hf
end GlobalTheory.OrbQuotProd
