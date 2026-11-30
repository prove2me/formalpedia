-- Prove2me | Definitions.hex_f9.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsGen
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:29:51.278542+00:00
-- url     : https://prove2.me/theorems/f91d27d6-3f89-5259-98b2-efb068939fbd
-- title:
--   Lifts Gen
-- statement:
--   Definitions and structural lemmas for Lifts Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LiftsGen.lean

import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.IndefR.Fin.Lifts
section Gen
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm Formalism.L2.DIV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Gen
end Formalism.IndefR.Fin.Lifts
end


