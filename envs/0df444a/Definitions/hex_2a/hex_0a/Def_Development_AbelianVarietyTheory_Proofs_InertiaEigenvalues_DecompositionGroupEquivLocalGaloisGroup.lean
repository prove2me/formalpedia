-- Prove2me | Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupEquivLocalGaloisGroup
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupEquivLocalGaloisGroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:27:55.78672+00:00
-- url     : https://prove2.me/theorems/2a0a5430-6599-4efa-a109-6ce4e03e016f
-- title:
--   Decomposition Group Equiv Local Galois Group
-- statement:
--   Definitions and structural lemmas for Decomposition Group Equiv Local Galois Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupEquivLocalGaloisGroup.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_2b.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_MemSpanLIff
import Definitions.hex_47.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_MemIntegralClosureIffMemBall
import Definitions.hex_cc.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_ExistsDen
import Definitions.hex_6e.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_IsEquivAdicAbvNormAbv
import Definitions.hex_aa.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_SpanLIsMaximal
import Definitions.hex_bb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionGroupEquivPadicGaloisStatement
import Definitions.hex_1f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalInertiaIffMemPlaceInertiaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DecLocal
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
end GlobalTheory.DecLocal


