-- Prove2me | Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T08:40:57.057121+00:00
-- url     : https://prove2.me/theorems/465f44cb-9a36-477f-bef2-bea8b4a1982a
-- title:
--   Finsum Norm Neg
-- statement:
--   Definitions and structural lemmas for Finsum Norm Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinsumNormNeg.lean

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
namespace GlobalTheory.NormGauss
end GlobalTheory.NormGauss


