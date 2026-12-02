-- Prove2me | Definitions.hex_96.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsAddCommGrpIffElements
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsAddCommGrpIffElements
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:23:41.324009+00:00
-- url     : https://prove2.me/theorems/96c34508-7870-5dff-855e-9f10374a825c
-- title:
--   Preserves Filtered Colimits Add Comm Grp Iff Elements
-- statement:
--   Definitions and structural lemmas for Preserves Filtered Colimits Add Comm Grp Iff Elements, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreservesFilteredColimitsAddCommGrpIffElements.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
namespace GlobalTheory.EtC.FilteredElements
instance forgetPreservesSmall :
    PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{1}) :=
  preservesFilteredColimitsOfSize_shrink.{0, 1, 0, 1} _
end GlobalTheory.EtC.FilteredElements


