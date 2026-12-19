-- Prove2me | Definitions.hex_19.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_UnlLoc
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_UnlLoc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T13:45:43.734179+00:00
-- url     : https://prove2.me/theorems/199082c1-14aa-5647-97e2-be056aeab39e
-- title:
--   Unl Loc
-- statement:
--   Definitions and structural lemmas for Unl Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/UnlLoc.lean

import Mathlib
import Definitions.hex_84.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_JacProd
import Definitions.hex_45.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_SuppOfTypeOf
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalFactorOfSphericalSubquotient
import Definitions.hex_72.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalSegmentRepLengthOneUnramified
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_fa.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_DeterminantVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.Gal.TypesAndIwahori
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.Gal.TypesAndIwahori


