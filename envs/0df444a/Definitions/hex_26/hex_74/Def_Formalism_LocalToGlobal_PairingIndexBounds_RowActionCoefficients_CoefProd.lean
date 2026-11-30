-- Prove2me | Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:16:40.428235+00:00
-- url     : https://prove2.me/theorems/26743e46-992c-580c-b849-419ff89f0e56
-- title:
--   Coef Prod
-- statement:
--   Definitions and structural lemmas for Coef Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/CoefProd.lean

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.PairingIndexBounds.Ent
def CoefProd : Prop :=
  ∀ (R B σ τ : Type) [CommRing R] [Fintype B] (xm : B → σ → τ), (Function.Injective fun x : B × σ => xm x.1 x.2) →
    ∀ (H : B → MvPolynomial σ R) (p : B → σ →₀ ℕ),
      coeff (∑ b, (p b).mapDomain (xm b)) (∏ b, rename (xm b) (H b)) = ∏ b, coeff (p b) (H b)
end Formalism.L2.PairingIndexBounds.Ent


