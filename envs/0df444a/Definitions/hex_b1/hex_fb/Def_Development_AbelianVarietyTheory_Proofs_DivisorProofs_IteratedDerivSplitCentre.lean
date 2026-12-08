-- Prove2me | Definitions.hex_b1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivSplitCentre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivSplitCentre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:05:59.636685+00:00
-- url     : https://prove2.me/theorems/b1fbe5af-21a0-5bb9-8c7e-ad9b631a2ab0
-- title:
--   Iterated Deriv Split Centre
-- statement:
--   Definitions and structural lemmas for Iterated Deriv Split Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivSplitCentre.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfQdetMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace MeasureTheory
noncomputable section
namespace GlobalTheory.CuspRep.SplitDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CuspRep.SplitDeriv


