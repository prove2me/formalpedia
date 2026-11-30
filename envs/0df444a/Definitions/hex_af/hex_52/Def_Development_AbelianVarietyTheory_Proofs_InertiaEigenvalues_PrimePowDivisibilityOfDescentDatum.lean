-- Prove2me | Definitions.hex_af.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:00:16.23299+00:00
-- url     : https://prove2.me/theorems/af52b72c-7b50-5cad-b885-a4787b4d3088
-- title:
--   Prime Pow Divisibility Of Descent Datum
-- statement:
--   Definitions and structural lemmas for Prime Pow Divisibility Of Descent Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowDivisibilityOfDescentDatum.lean

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.NgalDivisible
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
variable (D : BKDat O K l e a ι η H)
end GlobalTheory.NgalDivisible
namespace GlobalTheory.NgalDivisible
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
  (D : BKDat O K l e a ι η H)
end GlobalTheory.NgalDivisible


