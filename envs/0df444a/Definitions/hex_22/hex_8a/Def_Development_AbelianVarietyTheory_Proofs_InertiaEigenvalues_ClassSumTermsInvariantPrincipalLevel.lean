-- Prove2me | Definitions.hex_22.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumTermsInvariantPrincipalLevel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumTermsInvariantPrincipalLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:55.443141+00:00
-- url     : https://prove2.me/theorems/228ab577-5c77-5829-b48a-054c8c82a84c
-- title:
--   Class Sum Terms Invariant Principal Level
-- statement:
--   Definitions and structural lemmas for Class Sum Terms Invariant Principal Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSumTermsInvariantPrincipalLevel.lean

import Mathlib
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_62.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodFormsSpannedByThetaSeriesOfClassSums
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalLevelLeLevelCharactersAgreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
namespace GlobalTheory.PrincClassSum
end GlobalTheory.PrincClassSum


