-- Prove2me | Definitions.hex_42.hex_40.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:13:29.521292+00:00
-- url     : https://prove2.me/theorems/4240be48-4e30-4a1e-8293-d9838d6ce9a1
-- title:
--   Norm Bound
-- statement:
--   Definitions and structural lemmas for Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NormBound.lean

import Mathlib
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_3a.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PRootsOfUnityValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace LevelTowerAlt.LocalPrimeBound
section Dvr
variable (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K]
end Dvr
variable {L : Type} [Field L] [NumberField L]
end LevelTowerAlt.LocalPrimeBound


