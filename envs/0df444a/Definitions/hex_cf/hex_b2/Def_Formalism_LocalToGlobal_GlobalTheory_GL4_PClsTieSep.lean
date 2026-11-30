-- Prove2me | Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:29:10.58654+00:00
-- url     : https://prove2.me/theorems/cfb2fa9e-58a4-5110-a9e4-76b06e029765
-- title:
--   PCls Tie Sep
-- statement:
--   Definitions and structural lemmas for PCls Tie Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieSep.lean

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.UG IsDedekindDomain
open scoped TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end General
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


