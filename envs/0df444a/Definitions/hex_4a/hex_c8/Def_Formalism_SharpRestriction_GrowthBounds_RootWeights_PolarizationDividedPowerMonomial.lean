-- Prove2me | Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:08:25.858124+00:00
-- url     : https://prove2.me/theorems/4ac853b5-b37a-500b-8f04-aa1ce4650968
-- title:
--   Polarization Divided Power Monomial
-- statement:
--   Definitions and structural lemmas for Polarization Divided Power Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean

import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowersPreserveZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section ops
variable {K : Type} [Field K] {σ : Type}
def polarizationOperator (K : Type) [Field K] {σ : Type} (v w : σ) : Module.End K (MvPolynomial σ K) :=
  (LinearMap.mulLeft K (X v)) ∘ₗ (pderiv w).toLinearMap
end ops
section fact
variable {σ : Type}
end fact
end Formalism.MainNotions.G.GLWeightTheory


