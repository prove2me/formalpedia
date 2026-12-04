-- Prove2me | Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:26:59.994176+00:00
-- url     : https://prove2.me/theorems/385802c6-936b-5c69-9431-68510fb0a481
-- title:
--   Trace Of Not Finite
-- statement:
--   Definitions and structural lemmas for Trace Of Not Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOfNotFinite.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.ConjAvg
section Gen
variable {H : Type} [Group H]
end Gen
end GlobalTheory.ConjAvg
namespace GlobalTheory.ConjAvg
section Top
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end Top
end GlobalTheory.ConjAvg
namespace GlobalTheory.ConjAvg
section Tr
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Tr
end GlobalTheory.ConjAvg
namespace GlobalTheory.ConjAvg
section Main
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Main
end GlobalTheory.ConjAvg


