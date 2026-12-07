-- Prove2me | Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:38.222148+00:00
-- url     : https://prove2.me/theorems/2bb0f1ca-24c0-5601-a04a-bd80d3f5f708
-- title:
--   Congruence Subgroup Coset Decomposition
-- statement:
--   Definitions and structural lemmas for Congruence Subgroup Coset Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupCosetDecomposition.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (F) in

def Pv : ValueGroupWithZero F := valuation F ((uniformizer F : 𝒪[F]) : F)
section Main
end Main
end GlobalTheory.CompanionTheory.RankinStepC
end


