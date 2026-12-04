-- Prove2me | Definitions.hex_85.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrrRepQuotientOfFiniteGen
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrrRepQuotientOfFiniteGen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:57:50.235801+00:00
-- url     : https://prove2.me/theorems/855d1061-1fcc-56a0-b937-065d60f9a767
-- title:
--   Exists Irr Rep Quotient Of Finite Gen
-- statement:
--   Definitions and structural lemmas for Exists Irr Rep Quotient Of Finite Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrrRepQuotientOfFiniteGen.lean

import Mathlib
import Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinCuspOne
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial MeasureTheory Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DZero
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.DZero
end GlobalTheory.DZero


