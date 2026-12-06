-- Prove2me | Definitions.hex_8d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightVectorRealizationExists
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightVectorRealizationExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:56:44.214866+00:00
-- url     : https://prove2.me/theorems/8d723ce6-15af-5065-b405-625943139e36
-- title:
--   Weight Vector Realization Exists
-- statement:
--   Definitions and structural lemmas for Weight Vector Realization Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightVectorRealizationExists.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValCCuspOfSmul
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCuspFormsFullLattice
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsFurther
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.GeoTie


