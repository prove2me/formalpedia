-- Prove2me | Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:39:22.26936+00:00
-- url     : https://prove2.me/theorems/3b4c5caa-1e03-59a0-8217-5688edbb7165
-- title:
--   PCls Tie Int
-- statement:
--   Definitions and structural lemmas for PCls Tie Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end General
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


