-- Prove2me | Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:03:25.458593+00:00
-- url     : https://prove2.me/theorems/13092f97-87e4-4f53-8d61-9233cb88cfc4
-- title:
--   Third Estimate Of Numeric Facts
-- statement:
--   Definitions and structural lemmas for Third Estimate Of Numeric Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/ThirdEstimateOfNumericFacts.lean

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
structure NumT (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop where
  t9 : (L.sc.X'' D.R.n * thS L + 2) * (Real.log (2 * L.sc.X'' D.R.n) * (thW D L.sc * L.sc.w'' D.R.n + L.Sc)) ≤
    L.sc.a * L.sc.x ^ (-16 : ℝ)
  t1 : c1 L C * (L.sc.X'' D.R.n + 2) ≤ L.sc.b * L.sc.x ^ (-100 : ℝ)
  t1' : cfl D L.sc C * (L.sc.X'' D.R.n + 2) ≤ L.sc.b * L.sc.x ^ (-100 : ℝ)
namespace Nu
end Nu
end Formalism.MainNotions.AuxBlock8.Pf.G5
end


