-- Prove2me | Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
-- name    : GroundTheory_GlobalFields_Artin_ConductorOneDim
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:59.060377+00:00
-- url     : https://prove2.me/theorems/ea02eec4-98c4-59cc-bfb5-aaaf9ca75af3
-- title:
--   Conductor One Dim
-- statement:
--   Definitions and structural lemmas for Conductor One Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorOneDim.lean

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_bc.hex_25.Def_GroundTheory_LocalFields_ArtinConductorMax
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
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
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
namespace GroundTheory.Global
open IdeleGroup
section LocalConductor
variable {k M : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra k M] [ValuativeExtension k M] [FiniteDimensional k M] [IsGalois k M]
end LocalConductor
section Units
open ValuativeRel
variable {K : Type*} [Field K] [NumberField K]
end Units
section OneDim
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)
end OneDim
end GroundTheory.Global


