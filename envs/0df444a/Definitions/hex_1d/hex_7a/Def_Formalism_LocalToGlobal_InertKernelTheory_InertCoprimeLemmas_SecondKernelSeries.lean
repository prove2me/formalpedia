-- Prove2me | Definitions.hex_1d.hex_7a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelSeries
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelSeries
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:54:14.326564+00:00
-- url     : https://prove2.me/theorems/1d7af905-0aaf-5a0f-8a77-e643f45b953c
-- title:
--   Second Kernel Series
-- statement:
--   Definitions and structural lemmas for Second Kernel Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelSeries.lean

import Definitions.hex_25.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_TieSerPin
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
namespace Formalism.L2.KerInert.SecondKernelSeries
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances
end Formalism.L2.KerInert.SecondKernelSeries


