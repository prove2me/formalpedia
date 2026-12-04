-- Prove2me | Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T13:59:15.065948+00:00
-- url     : https://prove2.me/theorems/b4553461-5b30-53f2-afd2-cde692a05c2a
-- title:
--   Loc Prime VNormalised
-- statement:
--   Definitions and structural lemmas for Loc Prime VNormalised, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocPrimeVNormalised.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.NormVal
section General
variable {K : Type*} [Field K]
end General
open GlobalTheory.Per.Val
end GlobalTheory.HWL.NormVal


