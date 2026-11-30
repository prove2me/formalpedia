-- Prove2me | Definitions.hex_2f.hex_a8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIntegralOfLocalizationCoverUnitProduct
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_IsIntegralOfLocalizationCoverUnitProduct
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:43:07.19465+00:00
-- url     : https://prove2.me/theorems/2fa8d837-fd89-53e1-8aa0-2c7d93700e95
-- title:
--   Is Integral Of Localization Cover Unit Product
-- statement:
--   Definitions and structural lemmas for Is Integral Of Localization Cover Unit Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsIntegralOfLocalizationCoverUnitProduct.lean

import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Et
namespace UpperTheory.IntegralSubring
variable {A D B : Type} [CommRing A] [CommRing D] [Algebra A D] [CommRing B]
def sub (φ : B →+* D) (α : A →+* B) (h : φ.comp α = algebraMap A D) : Subalgebra A D :=
  { φ.range with
    algebraMap_mem' := fun r => ⟨α r, by rw [← h]; rfl⟩ }
end UpperTheory.IntegralSubring


