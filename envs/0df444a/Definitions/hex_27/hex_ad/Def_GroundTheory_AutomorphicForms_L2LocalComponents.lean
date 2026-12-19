-- Prove2me | Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
-- name    : GroundTheory_AutomorphicForms_L2LocalComponents
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:39:03.558546+00:00
-- url     : https://prove2.me/theorems/27adf61b-e5ff-5bff-8d03-c3ec868c7adf
-- title:
--   L2 Local Components
-- statement:
--   Definitions and structural lemmas for L2 Local Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents.lean

import Mathlib
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Theorems.hex_ae.hex_03.Thm_GroundTheory_Automorphic_CuspidalSpectrum_summandCuspForms_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
open CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalAutomorphicRepresentation
variable {μ : Measure (Reduction.normOneGL K n)} [μ.IsHaarMeasure]
def ofL2Summand (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V] (hV : (cuspRepT μ).IsInvariant V)
    (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible) : CuspidalAutomorphicRepresentation K n :=
  ofSummand V hV hirr (summandCuspForms_ne_bot μ V hV hirr)
end CuspidalAutomorphicRepresentation
open CuspidalAutomorphicRepresentation
variable {μ : Measure (Reduction.normOneGL K n)} [μ.IsHaarMeasure]
def L2SummandIsSupercuspidalAt (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V] (hV : (cuspRepT μ).IsInvariant V)
    (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) : Prop :=
  (ofL2Summand V hV hirr).IsSupercuspidalAt v
end AutomorphicForm
namespace CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
end CuspidalSpectrum
end
end GroundTheory.Automorphic


