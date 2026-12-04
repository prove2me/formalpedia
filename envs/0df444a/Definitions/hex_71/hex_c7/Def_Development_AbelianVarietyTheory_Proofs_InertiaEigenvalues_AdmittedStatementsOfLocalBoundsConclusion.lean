-- Prove2me | Definitions.hex_71.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmittedStatementsOfLocalBoundsConclusion
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmittedStatementsOfLocalBoundsConclusion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:37:23.663034+00:00
-- url     : https://prove2.me/theorems/71c7d947-0d13-50d2-963e-50b230ec4eb0
-- title:
--   Admitted Statements Of Local Bounds Conclusion
-- statement:
--   Definitions and structural lemmas for Admitted Statements Of Local Bounds Conclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmittedStatementsOfLocalBoundsConclusion.lean

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_39.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTableOfLocalBoundsStatement
import Definitions.hex_bc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesSizeConditionFiveStatement
import Definitions.hex_ae.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesSizeConditionSixStatement
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesVanishingExcludedStatement
import Definitions.hex_c6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesConditionTwoThreeStatement
import Definitions.hex_6f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesRamifiedTypePrimesStatement
import Definitions.hex_5f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesRowsAndBandStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
namespace GlobalTheory.NLink
end GlobalTheory.NLink


