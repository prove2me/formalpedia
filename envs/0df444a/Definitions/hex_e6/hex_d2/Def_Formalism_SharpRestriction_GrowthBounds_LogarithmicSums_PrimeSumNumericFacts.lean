-- Prove2me | Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:42:05.995041+00:00
-- url     : https://prove2.me/theorems/e6d2675f-4bab-5765-b39c-eb0cd8bec6fc
-- title:
--   Prime Sum Numeric Facts
-- statement:
--   Definitions and structural lemmas for Prime Sum Numeric Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeSumNumericFacts.lean

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_7a.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NinthBoundArithB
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
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
structure NumG5' (D : D7) (L : SizeData₂ D) (K : Consts) (C bo : ℝ) : Prop where
  one_le_card_tops : (1 : ℝ) ≤ (D.host.TT.card : ℝ)
  n1 : c1 L C * (L.sc.X'' D.R.n + 2) ≤ L.sc.a / L.sc.x
  n1' : cfl D L.sc C * (L.sc.X'' D.R.n + 2) ≤ L.sc.a / L.sc.x
  n2 : Real.log 4 * L.sc.p0 D.R.k * c2 L C ≤ L.sc.a / L.sc.x
  n3 : Real.log 4 * L.sc.X' * c3 L C bo ≤ 3 / 2 * (L.sc.a / L.sc.x)
  n4 : (Real.log L.sc.X' * (1 + Real.log L.sc.X')) * c4 K L C ≤ L.sc.a / L.sc.x
  n5 : 120 ≤ L.sc.x
  n7 : L.sc.x ^ (-2 + L.sc.eps) ≤ 1 / L.sc.x / 120
  n9 : (L.sc.X'' D.R.n * thS L + 2) * (Real.log (2 * L.sc.X'' D.R.n) * (thW D L.sc * L.sc.w'' D.R.n + L.Sc)) ≤
    L.sc.a / L.sc.x / 40
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
end Formalism.MainNotions.AuxBlock8.Pf.G5
end


