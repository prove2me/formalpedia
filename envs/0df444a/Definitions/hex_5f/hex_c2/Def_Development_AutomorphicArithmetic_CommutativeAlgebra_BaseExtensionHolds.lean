-- Prove2me | Definitions.hex_5f.hex_c2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BaseExtensionHolds
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_BaseExtensionHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:47:24.108665+00:00
-- url     : https://prove2.me/theorems/5fc2c31b-8391-51f4-9242-90650b7ca756
-- title:
--   Base Extension Holds
-- statement:
--   Definitions and structural lemmas for Base Extension Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BaseExtensionHolds.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_43.hex_76.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
namespace UpperTheory
section Local
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
def iota : 𝓞 E →+* Gal.Int.Geo.Ow w :=
  (algebraMap (𝓞 E) E).codRestrict (w.valuation E).valuationSubring
    (fun a => by
      rw [Valuation.mem_valuationSubring_iff]
      exact w.valuation_le_one a)
end Local
end UpperTheory


