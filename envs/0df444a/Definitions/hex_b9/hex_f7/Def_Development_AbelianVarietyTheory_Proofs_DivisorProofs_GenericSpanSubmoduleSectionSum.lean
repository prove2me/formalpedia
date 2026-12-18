-- Prove2me | Definitions.hex_b9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSpanSubmoduleSectionSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSpanSubmoduleSectionSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:23:29.540486+00:00
-- url     : https://prove2.me/theorems/b9f73d95-f3d3-55aa-b649-324eeb7ed09d
-- title:
--   Generic Span Submodule Section Sum
-- statement:
--   Definitions and structural lemmas for Generic Span Submodule Section Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericSpanSubmoduleSectionSum.lean

import Mathlib
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfTriangularFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.VB GlobalTheory.LieFilt GlobalTheory.GrFilt
open GlobalTheory.Twist (resM germ_resM)
open scoped Classical
namespace GlobalTheory.GrFilt
end GlobalTheory.GrFilt
end


