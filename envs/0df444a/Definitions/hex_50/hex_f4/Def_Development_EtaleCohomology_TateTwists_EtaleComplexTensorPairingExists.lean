-- Prove2me | Definitions.hex_50.hex_f4.Def_Development_EtaleCohomology_TateTwists_EtaleComplexTensorPairingExists
-- name    : Development_EtaleCohomology_TateTwists_EtaleComplexTensorPairingExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:10.570413+00:00
-- url     : https://prove2.me/theorems/50f44117-7e4f-55d0-9cd8-c2f3d73da6f1
-- title:
--   Etale Complex Tensor Pairing Exists
-- statement:
--   Definitions and structural lemmas for Etale Complex Tensor Pairing Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleComplexTensorPairingExists.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
def LateralTheory.EtaleFoundations.EtaleComplexTensorPairingExists : Prop :=
  ∀ (R : Type) [CommRing R] (I J : Cx R), ∃ (K : Cx R) (τ : Pair I J K), τ.IsTensor


