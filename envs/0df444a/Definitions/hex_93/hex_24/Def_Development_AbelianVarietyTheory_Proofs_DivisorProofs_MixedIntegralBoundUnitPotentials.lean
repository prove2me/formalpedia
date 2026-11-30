-- Prove2me | Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:49:18.775345+00:00
-- url     : https://prove2.me/theorems/932477c4-de31-497d-8d1a-9077e1e6c748
-- title:
--   Mixed Integral Bound Unit Potentials
-- statement:
--   Definitions and structural lemmas for Mixed Integral Bound Unit Potentials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
namespace GlobalTheory
namespace ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]
end ChernLevineNirenberg
end GlobalTheory
namespace GlobalTheory
namespace ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]
end ChernLevineNirenberg
end GlobalTheory
namespace GlobalTheory
namespace ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]
def mixedFactors {e : ℕ} (Om : LocPot X) (v : Fin e → X → ℝ) (S : Finset (Fin e)) :
    Fin e → LocPot X :=
  fun i => if i ∈ S then Om + LocPot.ofFun (v i) else Om
end ChernLevineNirenberg
end GlobalTheory


