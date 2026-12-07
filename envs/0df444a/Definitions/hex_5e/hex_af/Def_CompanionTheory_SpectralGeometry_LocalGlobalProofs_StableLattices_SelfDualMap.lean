-- Prove2me | Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:11:18.755359+00:00
-- url     : https://prove2.me/theorems/5eafc786-6224-5358-93f8-077434d03a48
-- title:
--   Self Dual Map
-- statement:
--   Definitions and structural lemmas for Self Dual Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SelfDualMap.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW.SdAny
section Unit
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
def evalE : (Unit → R) ≃ₜ+ R where
  toFun x := x ()
  invFun s := fun _ => s
  left_inv x := rfl
  right_inv s := rfl
  map_add' x y := rfl
  continuous_toFun := continuous_apply ()
  continuous_invFun := continuous_pi fun _ => continuous_id
variable [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
end Unit
end GlobalTheory.CompanionTheory.SW.SdAny


