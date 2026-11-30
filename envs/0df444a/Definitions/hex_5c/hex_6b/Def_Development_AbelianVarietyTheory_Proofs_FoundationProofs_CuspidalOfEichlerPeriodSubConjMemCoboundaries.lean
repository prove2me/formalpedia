-- Prove2me | Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:33:48.9426+00:00
-- url     : https://prove2.me/theorems/5c6bfc38-9082-52f4-91a3-2b9b218744c0
-- title:
--   Cuspidal Of Eichler Period Sub Conj Mem Coboundaries
-- statement:
--   Definitions and structural lemmas for Cuspidal Of Eichler Period Sub Conj Mem Coboundaries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspidalOfEichlerPeriodSubConjMemCoboundaries.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
namespace GlobalTheory.HeckeFamilyMatrices.Par
noncomputable def lam (w : ℕ) (x y : ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  ∑ i ∈ Finset.range (w + 1), (x ^ i * y ^ (w - i)) • lcoeff ℂ i
end GlobalTheory.HeckeFamilyMatrices.Par


