-- Prove2me | Definitions.hex_12.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedStateTransportHeqLevels
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedStateTransportHeqLevels
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:09:31.19303+00:00
-- url     : https://prove2.me/theorems/12ab177d-9198-54a4-9e8a-0c2e35945585
-- title:
--   Twisted State Transport Heq Levels
-- statement:
--   Definitions and structural lemmas for Twisted State Transport Heq Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedStateTransportHeqLevels.lean

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealIoX
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_2d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovedDataLaterStagesWithNewTwistStatement
import Definitions.hex_8c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalisedReadingTransportedNewTwistStatement
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadPackageTwistHeqStatement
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HeightCounting.Up
open GlobalTheory.Mem.R3.Tr
end GlobalTheory.HeightCounting.Up
end


