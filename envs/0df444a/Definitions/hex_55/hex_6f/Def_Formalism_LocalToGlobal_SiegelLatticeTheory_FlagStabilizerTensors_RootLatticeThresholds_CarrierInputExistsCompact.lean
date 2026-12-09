-- Prove2me | Definitions.hex_55.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsCompact
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T20:42:15.537078+00:00
-- url     : https://prove2.me/theorems/556f133a-5257-54fd-89bd-625c9d990a75
-- title:
--   Carrier Input Exists Compact
-- statement:
--   Definitions and structural lemmas for Carrier Input Exists Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierInputExistsCompact.lean

import Mathlib
import Definitions.hex_49.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPOfRepairedModel
import Definitions.hex_b9.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsClosedCompactSupportOf
import Definitions.hex_95.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityCompactSupport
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Matrix
namespace Formalism.L2.SG.Pf.CarrierT
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCMT2
end Formalism.L2.SG.Pf.CarrierT
open scoped Classical
open Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.SpectralTiesReal
open Formalism.L2.SG.AdBridge Formalism.L2.SG.DataInst Formalism.L2.SG.RealObj
end Formalism.L2.SG.SpectralTiesReal


