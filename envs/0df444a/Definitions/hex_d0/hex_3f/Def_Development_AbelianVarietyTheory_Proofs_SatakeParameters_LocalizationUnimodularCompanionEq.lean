-- Prove2me | Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:43:21.226129+00:00
-- url     : https://prove2.me/theorems/d03fb1f3-6b6c-5611-a272-99363c69a2f5
-- title:
--   Localization Unimodular Companion Eq
-- statement:
--   Definitions and structural lemmas for Localization Unimodular Companion Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
namespace GlobalTheory.CompanLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
abbrev conjO : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom (starRingEnd E)
example {N : ℕ} (σ : E →+* E) (J : Matrix (Fin N) (Fin N) E) (L : Submodule (𝓞 E) (Fin N → E)) (y : Fin N → E) :
    y ∈ Formalism.BasicNotions.dualSet σ J L ↔ ∀ x ∈ L, Formalism.UG.hform σ J x y ∈ (algebraMap (𝓞 E) E).range := Iff.rfl
end GlobalTheory.CompanLoc
namespace GlobalTheory
end GlobalTheory


