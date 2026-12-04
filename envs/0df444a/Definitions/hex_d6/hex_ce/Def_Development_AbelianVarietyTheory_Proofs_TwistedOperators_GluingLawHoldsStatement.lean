-- Prove2me | Definitions.hex_d6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHoldsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHoldsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:20:24.803538+00:00
-- url     : https://prove2.me/theorems/d6ce5a10-d8ac-5760-af4b-3321ecb93da6
-- title:
--   Gluing Law Holds Statement
-- statement:
--   Definitions and structural lemmas for Gluing Law Holds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluingLawHoldsStatement.lean

import Mathlib
import Definitions.hex_9c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHolds
import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


