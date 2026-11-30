-- Prove2me | Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentCharactersEqAndFrobeniusStable
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentCharactersEqAndFrobeniusStable
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:07.955557+00:00
-- url     : https://prove2.me/theorems/04a83a87-2ac4-4cd8-8e98-3fe740d7c016
-- title:
--   Tame Descent Characters Eq And Frobenius Stable
-- statement:
--   Definitions and structural lemmas for Tame Descent Characters Eq And Frobenius Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameDescentCharactersEqAndFrobeniusStable.lean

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
open PowerSeries Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [TameDescentExponentData K l e a]
namespace Descent
variable {P : PhiMod O K l e a ι} (Δ : Descent P)
end Descent
end GlobalTheory.BK


