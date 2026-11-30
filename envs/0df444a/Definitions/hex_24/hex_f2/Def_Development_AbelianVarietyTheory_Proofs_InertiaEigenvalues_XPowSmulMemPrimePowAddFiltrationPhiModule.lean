-- Prove2me | Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XPowSmulMemPrimePowAddFiltrationPhiModule
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XPowSmulMemPrimePowAddFiltrationPhiModule
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:48:31.997696+00:00
-- url     : https://prove2.me/theorems/24f21bf6-df45-5a7e-bfe7-35c6db8633ad
-- title:
--   XPow Smul Mem Prime Pow Add Filtration Phi Module
-- statement:
--   Definitions and structural lemmas for XPow Smul Mem Prime Pow Add Filtration Phi Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XPowSmulMemPrimePowAddFiltrationPhiModule.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BK
open PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e]
end GlobalTheory.BK


