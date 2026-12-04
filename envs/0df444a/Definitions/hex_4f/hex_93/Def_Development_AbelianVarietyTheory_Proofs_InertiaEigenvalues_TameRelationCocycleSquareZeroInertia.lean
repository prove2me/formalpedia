-- Prove2me | Definitions.hex_4f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameRelationCocycleSquareZeroInertia
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameRelationCocycleSquareZeroInertia
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:33:30.254744+00:00
-- url     : https://prove2.me/theorems/4f933144-10f5-51ee-aec0-6078e68b80f4
-- title:
--   Tame Relation Cocycle Square Zero Inertia
-- statement:
--   Definitions and structural lemmas for Tame Relation Cocycle Square Zero Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameRelationCocycleSquareZeroInertia.lean

import Mathlib
import Definitions.hex_e6.hex_a1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_OneAddPow
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
namespace GlobalTheory.TameRelation
open GlobalTheory.TameQuot
end GlobalTheory.TameRelation


