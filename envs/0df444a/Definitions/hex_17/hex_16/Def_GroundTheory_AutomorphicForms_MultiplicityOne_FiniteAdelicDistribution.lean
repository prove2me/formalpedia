-- Prove2me | Definitions.hex_17.hex_16.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicDistribution
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicDistribution
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:29:13.300537+00:00
-- url     : https://prove2.me/theorems/1716d4f0-9734-5baa-b909-b4315d6616c7
-- title:
--   Finite Adelic Distribution
-- statement:
--   Definitions and structural lemmas for Finite Adelic Distribution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicDistribution.lean

import Mathlib
import Definitions.hex_d5.hex_8b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicGroups
import Theorems.hex_b3.hex_22.Thm_GroundTheory_Automorphic_mem_locallyConstantCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter Set
open scoped RestrictedProduct
namespace GroundTheory.Automorphic
namespace Whittaker
noncomputable section
def pullL {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    locallyConstantCompactSupport Y ℂ ℂ →ₗ[ℂ] locallyConstantCompactSupport X ℂ ℂ where
  toFun φ := ⟨(φ : Y → ℂ) ∘ e, mem_locallyConstantCompactSupport.2
    ⟨φ.2.1.comp_continuous e.continuous, φ.2.2.comp_homeomorph e⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
end
end Whittaker
end GroundTheory.Automorphic


