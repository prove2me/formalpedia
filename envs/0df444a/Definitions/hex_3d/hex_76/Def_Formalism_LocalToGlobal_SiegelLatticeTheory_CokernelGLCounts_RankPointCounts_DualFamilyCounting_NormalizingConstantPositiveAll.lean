-- Prove2me | Definitions.hex_3d.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NormalizingConstantPositiveAll
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NormalizingConstantPositiveAll
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:55:20.465776+00:00
-- url     : https://prove2.me/theorems/3d76510a-f75f-5869-bdc5-d9474ed4c7e9
-- title:
--   Normalizing Constant Positive All
-- statement:
--   Definitions and structural lemmas for Normalizing Constant Positive All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NormalizingConstantPositiveAll.lean

import Mathlib
import Definitions.hex_0a.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcAllC
import Definitions.hex_db.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowFormAllOf
import Definitions.hex_3c.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Rescale
import Definitions.hex_c9.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpValAll
import Definitions.hex_b0.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXDens
import Definitions.hex_36.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataTies
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_83.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdConvHoldsGen
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_0d.hex_c1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocFramePrim
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.NcAllC
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.LocVol
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Formalism.L2.SG.PoincareAmplitudeLowerBounds
  Formalism.L2.SG.DataInst Formalism.L2.SG.CntLocal NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.NcAllC


