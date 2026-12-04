-- Prove2me | Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfMapEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfMapEqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:34:13.241681+00:00
-- url     : https://prove2.me/theorems/3f54b23e-b44c-57c9-b540-9f12155ac221
-- title:
--   CDvd Of Map Eq Zero
-- statement:
--   Definitions and structural lemmas for CDvd Of Map Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CDvdOfMapEqZero.lean

import Mathlib
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.Cyc
namespace GlobalTheory.PrismS
section Act
variable {l : ℕ} [hl : Fact l.Prime] {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ_[l] A]
  [Algebra ℤ_[l] B]
def phiS (σ : A →ₐ[ℤ_[l]] A) : A⟦X⟧ →+* A⟦X⟧ := (PowerSeries.map σ.toRingHom).comp (phi l A).toRingHom
end Act
end GlobalTheory.PrismS


