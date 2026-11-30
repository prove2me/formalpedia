-- Prove2me | Definitions.hex_54.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulRatTupEq
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulRatTupEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:45:55.639967+00:00
-- url     : https://prove2.me/theorems/54daf4f9-f636-5f75-ae6c-f4b5e0e600a8
-- title:
--   Exists Smul Rat Tup Eq
-- statement:
--   Definitions and structural lemmas for Exists Smul Rat Tup Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmulRatTupEq.lean

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_7f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadBaseChangeIsFieldOrSplit
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivOfRetractions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal Matrix
namespace GlobalTheory.LocalWittND
end GlobalTheory.LocalWittND


