-- Prove2me | Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
-- name    : GroundTheory_LocalFields_LubinTateReciprocity_Descent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:58.927461+00:00
-- url     : https://prove2.me/theorems/3bbffc73-c9f7-57b8-9e43-fdb58f851bef
-- title:
--   Descent
-- statement:
--   Definitions and structural lemmas for Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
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
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
namespace GroundTheory.LocalField
section PsEval
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
end PsEval
section Weierstrass
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]} (hπ : Irreducible π) (m : ℕ)
variable {L : Type*} [Field L] [Algebra K L]
end Weierstrass
section Iterate
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π)
end Iterate
section Maps
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {B : Type*} [CommRing B] [Algebra 𝒪[K] B]
end Maps
section Unramified
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
  [IsGalois K Ω]
end Unramified
section Descent
variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
  [IsGalois K Ω] [IsSepClosed Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) (u : 𝒪[K]ˣ) (m : ℕ)
end Descent
end GroundTheory.LocalField


