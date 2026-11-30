-- Prove2me | Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:16:55.218646+00:00
-- url     : https://prove2.me/theorems/2abdef66-42ce-4cd3-8ee2-22998154ca67
-- title:
--   Exists Local Component Unitary Matrix
-- statement:
--   Definitions and structural lemmas for Exists Local Component Unitary Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLocalComponentUnitaryMatrix.lean

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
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
namespace GlobalTheory.LocalComponent
end GlobalTheory.LocalComponent


