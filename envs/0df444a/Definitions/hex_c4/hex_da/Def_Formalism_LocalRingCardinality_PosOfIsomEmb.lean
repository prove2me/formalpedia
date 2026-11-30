-- Prove2me | Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
-- name    : Formalism_LocalRingCardinality_PosOfIsomEmb
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:17:44.513217+00:00
-- url     : https://prove2.me/theorems/c4daf5cd-5db0-438a-86c6-5bea84d3c571
-- title:
--   Pos Of Isom Emb
-- statement:
--   Definitions and structural lemmas for Pos Of Isom Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions
open NumberField
section gen
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end gen
section spaces
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
  [Algebra F E]
end spaces
namespace D7
variable (D : D7)
end D7
end Formalism.BasicNotions
end


