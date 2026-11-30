-- Prove2me | Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingEqIntegralAddEisensteinFiltration
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingEqIntegralAddEisensteinFiltration
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:02:06.622903+00:00
-- url     : https://prove2.me/theorems/b8eab919-dbd6-4f69-9aca-734b8bce0e6b
-- title:
--   Breuil Ring Eq Integral Add Eisenstein Filtration
-- statement:
--   Definitions and structural lemmas for Breuil Ring Eq Integral Add Eisenstein Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilRingEqIntegralAddEisensteinFiltration.lean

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
noncomputable section
namespace GlobalTheory.BK.SDec
open Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
variable (K) in

def beta (e : ℕ) (c : K) (m k : ℕ) : K :=
  c * (((m / e).choose k : K) * (k.factorial : K) * (-(l : K)) ^ (m / e - k))
end GlobalTheory.BK.SDec
namespace GlobalTheory.BK.SDec
open Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
end GlobalTheory.BK.SDec
namespace GlobalTheory.BK.SDec
open Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
end GlobalTheory.BK.SDec


