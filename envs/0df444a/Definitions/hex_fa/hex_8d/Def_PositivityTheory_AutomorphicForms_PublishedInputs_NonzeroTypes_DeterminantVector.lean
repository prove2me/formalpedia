-- Prove2me | Definitions.hex_fa.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_DeterminantVector
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_DeterminantVector
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T09:58:47.481279+00:00
-- url     : https://prove2.me/theorems/fa8dd810-c84a-53fa-ac3d-9aabcdb9bd1b
-- title:
--   Determinant Vector
-- statement:
--   Definitions and structural lemmas for Determinant Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/DeterminantVector.lean

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.TNZ
namespace DeterminantVector
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end DeterminantVector
end UpperTheory.TNZ


