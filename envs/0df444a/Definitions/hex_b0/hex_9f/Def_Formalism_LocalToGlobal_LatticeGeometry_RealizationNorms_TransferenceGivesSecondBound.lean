-- Prove2me | Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
-- name    : Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:14:05.273688+00:00
-- url     : https://prove2.me/theorems/b09ffd93-3cf0-447c-a756-6faf8b957039
-- title:
--   Transference Gives Second Bound
-- statement:
--   Definitions and structural lemmas for Transference Gives Second Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/TransferenceGivesSecondBound.lean

import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.Geo.Rec
open Formalism.BasicNotions
def IntersectionBoundStatement : Prop :=
  ∀ (D : D7) (X : Formalism.MainNotions.WeightFamilies.Prov D) (CR : ℝ), Formalism.MainNotions.WeightFamilies.TransferenceBound X CR
def SecondBoundForAllData : Prop :=
  ∀ (D : D7) (X : Formalism.MainNotions.WeightFamilies.Prov D) (CR : ℝ), Formalism.MainNotions.WeightFamilies.Conclusion2 X CR
def TransferenceGivesSecondBound : Prop := IntersectionBoundStatement → SecondBoundForAllData
end Formalism.L2.Geo.Rec


