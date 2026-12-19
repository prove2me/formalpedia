-- Prove2me | Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
-- name    : GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:31:23.496284+00:00
-- url     : https://prove2.me/theorems/bbbc5ba3-28a2-5e9a-aa78-b2f165dbcb32
-- title:
--   Local Components
-- statement:
--   Definitions and structural lemmas for Local Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/LocalComponents.lean

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (GL (Fin n) F) V} {π' : Representation ℂ (GL (Fin n) F) V'}
end Parabolic
namespace AutomorphicForm
open CuspidalSpectrum Parabolic
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalAutomorphicRepresentation
variable (π : CuspidalAutomorphicRepresentation K n)
def IsSupercuspidalAt (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ D : AdelicDecomposition π.toModule, IsSupercuspidal (D.finite.π v)
variable {μ : Measure (Reduction.normOneGL K n)} [μ.IsHaarMeasure]
end CuspidalAutomorphicRepresentation
end AutomorphicForm
end
end GroundTheory.Automorphic


