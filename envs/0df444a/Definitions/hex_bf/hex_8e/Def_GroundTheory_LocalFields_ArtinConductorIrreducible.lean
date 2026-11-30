-- Prove2me | Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
-- name    : GroundTheory_LocalFields_ArtinConductorIrreducible
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:00.533344+00:00
-- url     : https://prove2.me/theorems/bf8e0869-1111-5594-8c22-3f0b61ded857
-- title:
--   Artin Conductor Irreducible
-- statement:
--   Definitions and structural lemmas for Artin Conductor Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorIrreducible.lean

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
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
section Linear
end Linear
section ConductorDiscriminant
variable [IsGalois K L]
end ConductorDiscriminant
section Induced
variable (M : IntermediateField K L)
variable [IsGalois K L]
end Induced
end GroundTheory.LocalField


