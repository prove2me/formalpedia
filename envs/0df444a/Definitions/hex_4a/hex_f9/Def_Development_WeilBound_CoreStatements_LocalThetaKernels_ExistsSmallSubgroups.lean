-- Prove2me | Definitions.hex_4a.hex_f9.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_ExistsSmallSubgroups
-- name    : Development_WeilBound_CoreStatements_LocalThetaKernels_ExistsSmallSubgroups
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:40:30.57992+00:00
-- url     : https://prove2.me/theorems/4af9dd6c-740c-59e5-8fec-ba0348c0f29b
-- title:
--   Exists Small Subgroups
-- statement:
--   Definitions and structural lemmas for Exists Small Subgroups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/ExistsSmallSubgroups.lean

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKH.Locrep
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end PositivityTheory.ThKH.Locrep


