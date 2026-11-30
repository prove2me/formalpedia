-- Prove2me | Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T19:10:55.732038+00:00
-- url     : https://prove2.me/theorems/01e74a6f-22bd-5b92-a571-80842a4fa9ba
-- title:
--   Descent Estimate Down Up
-- statement:
--   Definitions and structural lemmas for Descent Estimate Down Up, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DescentEstimateDownUp.lean

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows
section Coprime
variable {O : Type} [CommRing O]
end Coprime
section Scalar
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Scalar
section Linear
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def extF {r : ℕ} (φ : (Fin r → O) →ₗ[O] O) :
    (Fin r → PowerSeries O) →ₗ[PowerSeries O] PowerSeries O :=
  ∑ i, PowerSeries.C (φ (fun j => if i = j then 1 else 0)) • LinearMap.proj i
end Linear
section Levels
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Levels
section Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Model
section Words
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Words
end Formalism.ExponentWindows


