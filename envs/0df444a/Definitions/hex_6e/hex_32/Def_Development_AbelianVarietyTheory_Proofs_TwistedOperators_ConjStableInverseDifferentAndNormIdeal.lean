-- Prove2me | Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjStableInverseDifferentAndNormIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjStableInverseDifferentAndNormIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:56:40.171164+00:00
-- url     : https://prove2.me/theorems/6e3212e6-33a3-5a1b-a65d-b3d7fdedb72a
-- title:
--   Conj Stable Inverse Different And Norm Ideal
-- statement:
--   Definitions and structural lemmas for Conj Stable Inverse Different And Norm Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjStableInverseDifferentAndNormIdeal.lean

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar


