-- Prove2me | Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
-- name    : GroundTheory_LocalFields_ConductorMatch
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:13:25.087153+00:00
-- url     : https://prove2.me/theorems/f3294a1e-03a6-50e9-9685-226afccc3db8
-- title:
--   Conductor Match
-- statement:
--   Definitions and structural lemmas for Conductor Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean

import Mathlib
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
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
open ValuativeRel
namespace GroundTheory.LocalField
section Def
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L]
def conductor : ℕ :=
  sInf {n : ℕ | unitFiltrationUnits K n ≤ (normUnits K L).range}
end Def
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
section Conductor
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
end Conductor
section Ab
variable (K Ω) in

def upperRamificationGroupAb (v : ℝ) :
    Subgroup (maximalAbelianExtension K Ω ≃ₐ[K] maximalAbelianExtension K Ω) :=
  ⨅ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L),
    (upperRamificationGroup K L v).comap (restrictAb L (le_maximalAbelianExtension L))
end Ab
end GroundTheory.LocalField


