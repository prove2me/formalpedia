-- Prove2me | Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
-- name    : GroundTheory_LocalFields_LocalArtinMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:56:28.425382+00:00
-- url     : https://prove2.me/theorems/4e94facf-41c9-52f2-9ffa-ff5c8d30ca9c
-- title:
--   Local Artin Map
-- statement:
--   Definitions and structural lemmas for Local Artin Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinMap.lean

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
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
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
section Def
variable (K Ω) in

def localArtinMap :
    Kˣ →* (maximalAbelianExtension K Ω ≃ₐ[K] maximalAbelianExtension K Ω) :=
  (topologicalAbelianizationEquiv K Ω).toMulEquiv.toMonoidHom.comp (localReciprocityLimit K Ω)
end Def
section Unramified
instance isAbelianGalois_maximalUnramifiedExtension :
    IsAbelianGalois K (maximalUnramifiedExtension K Ω) :=
  { toIsMulCommutative := ⟨⟨fun σ τ => (maximalUnramifiedExtensionGaloisEquiv K Ω).injective (by
      rw [map_mul, map_mul, mul_comm])⟩⟩ }
theorem maximalUnramifiedExtension_le_maximalAbelianExtension :
    maximalUnramifiedExtension K Ω ≤ maximalAbelianExtension K Ω :=
  le_maximalAbelianExtension _
end Unramified
section Topology
end Topology
section Injective
end Injective
end GroundTheory.LocalField


