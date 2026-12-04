-- Prove2me | Definitions.hex_dd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:03:52.095145+00:00
-- url     : https://prove2.me/theorems/dd7ac138-2e01-543e-9979-cced401aa76e
-- title:
--   Reproducing Identity Extends Harish Chandra Span
-- statement:
--   Definitions and structural lemmas for Reproducing Identity Extends Harish Chandra Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReproducingIdentityExtendsHarishChandraSpan.lean

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
namespace GlobalTheory.HCF.ReproSpan
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.HCF.ReproSpan


