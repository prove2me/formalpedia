-- Prove2me | Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsOrth
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsOrth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:37:51.973835+00:00
-- url     : https://prove2.me/theorems/9c411301-12c0-57ff-8bc1-3653c51532fd
-- title:
--   Jets Orth
-- statement:
--   Definitions and structural lemmas for Jets Orth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsOrth.lean

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.OrthonormalJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.L2.KerInert.OrthonormalJets
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker OrthonormalJets
end Formalism.L2.KerInert


