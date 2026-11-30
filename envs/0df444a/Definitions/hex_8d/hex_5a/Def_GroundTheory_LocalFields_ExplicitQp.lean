-- Prove2me | Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
-- name    : GroundTheory_LocalFields_ExplicitQp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:04:42.880711+00:00
-- url     : https://prove2.me/theorems/8d5adf01-3ed5-5e4e-9d6a-cf2227e3ced1
-- title:
--   Explicit Qp
-- statement:
--   Definitions and structural lemmas for Explicit Qp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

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
open IntermediateField ValuativeRel
namespace GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
section Bridge
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
end Bridge
section Multiplicative
namespace Padic
variable (p : ℕ) [hp : Fact p.Prime]
end Padic
end Multiplicative
section Points
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
end Points
section PadicPoints
namespace Padic
variable (p : ℕ) [hp : Fact p.Prime]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
end Padic
end PadicPoints
section Explicit
namespace Padic
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosure ℚ_[p] Ω]
def integerUnit (u : ℤ_[p]ˣ) : 𝒪[ℚ_[p]]ˣ :=
  Units.map (PadicRank.padicIntEquivInteger p : ℤ_[p] →* 𝒪[ℚ_[p]]) u
end Padic
end Explicit
end GroundTheory.LocalField


