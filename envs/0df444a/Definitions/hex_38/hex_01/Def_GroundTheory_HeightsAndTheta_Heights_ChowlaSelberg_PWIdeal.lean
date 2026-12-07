-- Prove2me | Definitions.hex_38.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:56.224738+00:00
-- url     : https://prove2.me/theorems/3801f74a-d5bf-50fc-9389-ce068b7215b5
-- title:
--   PWIdeal
-- statement:
--   Definitions and structural lemmas for PWIdeal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_4c.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealField
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
def WIdealAt (σ : K →+* ℂ) (L : PeriodPair) (𝔞 : (Ideal (𝓞 K))⁰) : Prop :=
  IsAlgebraic ℚ (discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔞)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (ι : K →+* F) (τ : F →+* ℂ), τ.comp ι = σ →
      discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔞) ∈ Set.range τ →
        ∃ w : 𝓞 F, τ (w : F) = discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔞) ∧
          Ideal.span {w} = Ideal.map (RingOfIntegers.mapRingHom ι) (𝔞 : Ideal (𝓞 K)) ^ 12
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


