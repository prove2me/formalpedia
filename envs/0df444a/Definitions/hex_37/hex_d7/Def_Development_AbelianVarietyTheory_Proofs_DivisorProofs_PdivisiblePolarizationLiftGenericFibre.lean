-- Prove2me | Definitions.hex_37.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisiblePolarizationLiftGenericFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisiblePolarizationLiftGenericFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:05:21.509412+00:00
-- url     : https://prove2.me/theorems/37d7603b-1409-540b-afa8-cf166ea3a1c0
-- title:
--   Pdivisible Polarization Lift Generic Fibre
-- statement:
--   Definitions and structural lemmas for Pdivisible Polarization Lift Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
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
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
namespace GlobalTheory.BadPt
section SlopeTestRemainingChoices
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H L : PDivGroup p O}
end SlopeTestRemainingChoices
section Main
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {Γ : PDivGroup p R} {𝒜 : PDivGroup p K} [Module R 𝒜.RigExt] [IsScalarTower R K 𝒜.RigExt]
end Main
end GlobalTheory.BadPt


