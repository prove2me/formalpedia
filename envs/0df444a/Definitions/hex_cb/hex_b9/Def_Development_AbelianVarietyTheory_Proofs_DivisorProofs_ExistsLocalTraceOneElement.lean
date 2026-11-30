-- Prove2me | Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalTraceOneElement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalTraceOneElement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:10:15.199261+00:00
-- url     : https://prove2.me/theorems/cbb9a35a-05bf-4779-9d89-073936a71edc
-- title:
--   Exists Local Trace One Element
-- statement:
--   Definitions and structural lemmas for Exists Local Trace One Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalTraceOneElement.lean

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
namespace GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.TamOne


