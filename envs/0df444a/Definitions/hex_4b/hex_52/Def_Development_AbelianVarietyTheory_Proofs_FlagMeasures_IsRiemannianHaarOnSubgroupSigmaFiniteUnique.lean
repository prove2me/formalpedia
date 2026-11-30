-- Prove2me | Definitions.hex_4b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupSigmaFiniteUnique
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupSigmaFiniteUnique
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:48:38.322902+00:00
-- url     : https://prove2.me/theorems/4b52662e-d1b6-5e3b-ae79-5956cdf2e1e7
-- title:
--   Is Riemannian Haar On Subgroup Sigma Finite Unique
-- statement:
--   Definitions and structural lemmas for Is Riemannian Haar On Subgroup Sigma Finite Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsRiemannianHaarOnSubgroupSigmaFiniteUnique.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.GaugeSubHaar
open Topology
end GlobalTheory.GaugeSubHaar


