-- Prove2me | Definitions.hex_1b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RayClassFieldInfModulusEqSup
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RayClassFieldInfModulusEqSup
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:40:13.674056+00:00
-- url     : https://prove2.me/theorems/1b842c2e-94f5-5bb3-a623-59d09cdd4382
-- title:
--   Ray Class Field Inf Modulus Eq Sup
-- statement:
--   Definitions and structural lemmas for Ray Class Field Inf Modulus Eq Sup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RayClassFieldInfModulusEqSup.lean

import Mathlib
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRayPrincipalIdealsInfOfUnitsPmOne
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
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
open NumberField IsDedekindDomain
namespace GlobalTheory.RayCompositum
open GlobalTheory.NT GlobalTheory.FieldSize GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare GlobalTheory.RayMaximal
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.RayCompositum
end


