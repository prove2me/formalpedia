-- Prove2me | Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
-- name    : GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:09.089935+00:00
-- url     : https://prove2.me/theorems/63533ccb-19a8-5991-8b73-8ceffa5fa25a
-- title:
--   Conductor
-- statement:
--   Definitions and structural lemmas for Conductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean

import Mathlib
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Theorems.hex_2c.hex_f8.Thm_GroundTheory_Global_finprod_asIdeal_pow_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function
open scoped NumberField.LiesOver
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K]
namespace Modulus
variable (𝔪 : Modulus K)
end Modulus
section Conductor
variable (K) (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
def Modulus.conductor : Modulus K where
  ideal := ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localConductorExponent L v
  ideal_ne_bot := finprod_asIdeal_pow_ne_bot _
  real := {w | infiniteLocalSymbol L w.1 ≠ 1}
variable {K}
namespace Modulus
end Modulus
end Conductor
section RayClassField
variable {K : Type u} [Field K] [NumberField K] {Ω : Type u} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
namespace Modulus
end Modulus
end RayClassField
end
end GroundTheory.Global


