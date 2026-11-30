-- Prove2me | Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
-- name    : GroundTheory_LocalFields_ArtinConductorInduced
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:19:37.480488+00:00
-- url     : https://prove2.me/theorems/592f5969-ad1a-5c44-bbe0-6c770aef9389
-- title:
--   Artin Conductor Induced
-- statement:
--   Definitions and structural lemmas for Artin Conductor Induced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorInduced.lean

import Mathlib
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
section Induced
variable (M : IntermediateField K L)
variable {M} in
open Classical in

def inducedFun (ψ : (L ≃ₐ[M] L) → ℂ) (s : L ≃ₐ[K] L) : ℂ :=
  (Nat.card (L ≃ₐ[M] L) : ℂ)⁻¹ * ∑ t : L ≃ₐ[K] L, ∑ h : L ≃ₐ[M] L,
    if h.restrictScalars K = t⁻¹ * s * t then ψ h else 0
variable [IsGalois K L]
end Induced
end GroundTheory.LocalField


