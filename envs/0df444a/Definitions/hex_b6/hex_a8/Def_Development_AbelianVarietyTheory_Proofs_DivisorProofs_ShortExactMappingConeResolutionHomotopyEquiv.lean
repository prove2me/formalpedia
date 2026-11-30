-- Prove2me | Definitions.hex_b6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMappingConeResolutionHomotopyEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMappingConeResolutionHomotopyEquiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T22:35:50.99449+00:00
-- url     : https://prove2.me/theorems/b6a8c655-483a-5297-88e2-05f9a114b191
-- title:
--   Short Exact Mapping Cone Resolution Homotopy Equiv
-- statement:
--   Definitions and structural lemmas for Short Exact Mapping Cone Resolution Homotopy Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactMappingConeResolutionHomotopyEquiv.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC.ConeRes
variable {C : Type*} [Category C] [Abelian C]
variable {R : Type} [CommRing R]
instance resAug_quasiIso (F : Shv R) : QuasiIso (resAug F) := (inferInstance : QuasiIso (injectiveResolution F).ι')
instance res_isKInjective (F : Shv R) : (res R F).IsKInjective :=
  inferInstanceAs ((injectiveResolution F).cochainComplex.IsKInjective)
end GlobalTheory.EtC.ConeRes


