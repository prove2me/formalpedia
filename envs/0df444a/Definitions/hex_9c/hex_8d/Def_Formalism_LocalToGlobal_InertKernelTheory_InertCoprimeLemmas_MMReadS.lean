-- Prove2me | Definitions.hex_9c.hex_8d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMReadS
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMReadS
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T07:24:17.089395+00:00
-- url     : https://prove2.me/theorems/9c8db004-cac3-503e-bc05-30c2e167cdfe
-- title:
--   MMRead S
-- statement:
--   Definitions and structural lemmas for MMRead S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMReadS.lean

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
open ParameterChangeLemmas IntegralOrthonormalChange
end Formalism.L2.KerInert


