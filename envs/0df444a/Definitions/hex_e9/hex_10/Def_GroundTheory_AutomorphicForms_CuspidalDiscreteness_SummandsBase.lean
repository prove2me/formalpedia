-- Prove2me | Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T08:09:38.690618+00:00
-- url     : https://prove2.me/theorems/e9102878-7880-53fc-ab19-0452aff77a28
-- title:
--   Summands Base
-- statement:
--   Definitions and structural lemmas for Summands Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsBase.lean

import Mathlib
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
namespace GroundTheory.Automorphic
noncomputable section
namespace BanachRep
variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def comp (π : BanachRep G E) (f : G' →* G) (hf : Continuous f) : BanachRep G' E where
  toHom := π.toHom.comp f
  continuous_orbit' v := (π.continuous_orbit v).comp hf
end BanachRep
namespace CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (K n) in

def archP : archGroup K n →* Reduction.normOneGL K n :=
  (archProj K n).comp (archGroup K n).subtype
theorem continuous_archP : Continuous (archP K n) :=
  continuous_archProj.comp continuous_subtype_val
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
def cuspBanachRep : BanachRep (Reduction.normOneGL K n) (cuspidalL2 μ) :=
  BanachRep.ofUnitary (cuspRep μ)
def archRep : BanachRep (archGroup K n) (cuspidalL2 μ) :=
  BanachRep.comp (cuspBanachRep μ) (archP K n) continuous_archP
end CuspidalSpectrum
end
end GroundTheory.Automorphic


