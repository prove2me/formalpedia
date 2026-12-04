-- Prove2me | Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducible
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:56:51.525623+00:00
-- url     : https://prove2.me/theorems/e550badf-5408-5240-927c-9dee2af3fee1
-- title:
--   Pi Exterior Tensor Smooth Irreducible Is Irreducible
-- statement:
--   Definitions and structural lemmas for Pi Exterior Tensor Smooth Irreducible Is Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiExteriorTensorSmoothIrreducibleIsIrreducible.lean

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTensorProductHasFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ExtTensorIrr
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
end GlobalTheory.ExtTensorIrr


