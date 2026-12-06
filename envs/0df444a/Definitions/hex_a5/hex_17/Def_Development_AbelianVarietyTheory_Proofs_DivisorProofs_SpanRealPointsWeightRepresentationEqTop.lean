-- Prove2me | Definitions.hex_a5.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRealPointsWeightRepresentationEqTop
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRealPointsWeightRepresentationEqTop
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:31.035262+00:00
-- url     : https://prove2.me/theorems/a517f137-6a2a-5a6d-9415-a291a46c9fad
-- title:
--   Span Real Points Weight Representation Eq Top
-- statement:
--   Definitions and structural lemmas for Span Real Points Weight Representation Eq Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRealPointsWeightRepresentationEqTop.lean

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_20.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicMapPhiInjective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BCT.TrKer
end GlobalTheory.BCT.TrKer


