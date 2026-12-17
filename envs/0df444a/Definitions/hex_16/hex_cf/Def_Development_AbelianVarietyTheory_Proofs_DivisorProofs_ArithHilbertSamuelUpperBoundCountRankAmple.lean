-- Prove2me | Definitions.hex_16.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelUpperBoundCountRankAmple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelUpperBoundCountRankAmple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:45.972562+00:00
-- url     : https://prove2.me/theorems/16cf84fb-b952-5491-8642-c8e8b52a1311
-- title:
--   Arith Hilbert Samuel Upper Bound Count Rank Ample
-- statement:
--   Definitions and structural lemmas for Arith Hilbert Samuel Upper Bound Count Rank Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelUpperBoundCountRankAmple.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsEqSumAevalBoundedIntCoeffAmpleStatement
import Definitions.hex_ea.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBoundedHomogeneousIntFormFamiliesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
namespace GlobalTheory.HSAmp.HSUpper
noncomputable def polyComb {K : Type} [Field K] {D δ : ℕ} (x : Fin (D + 1) → K) (w : Fin δ → K) (n : ℕ) :
    (Fin δ → MvPolynomial.homogeneousSubmodule (Fin (D + 1)) ℤ n) →ₗ[ℤ] K :=
  ∑ i : Fin δ, LinearMap.mulRight ℤ (w i) ∘ₗ (MvPolynomial.aeval x).toLinearMap ∘ₗ
    (MvPolynomial.homogeneousSubmodule (Fin (D + 1)) ℤ n).subtype ∘ₗ LinearMap.proj i
end GlobalTheory.HSAmp.HSUpper


