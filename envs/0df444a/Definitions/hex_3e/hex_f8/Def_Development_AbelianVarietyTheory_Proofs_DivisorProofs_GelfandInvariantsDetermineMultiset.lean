-- Prove2me | Definitions.hex_3e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsDetermineMultiset
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsDetermineMultiset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:25:06.949277+00:00
-- url     : https://prove2.me/theorems/3ef8ce10-8e9b-552f-981a-c1a5f47614de
-- title:
--   Gelfand Invariants Determine Multiset
-- statement:
--   Definitions and structural lemmas for Gelfand Invariants Determine Multiset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandInvariantsDetermineMultiset.lean

import Mathlib
import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_9f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfand
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
namespace GlobalTheory.GelfandInj
open Finset Polynomial
end GlobalTheory.GelfandInj


