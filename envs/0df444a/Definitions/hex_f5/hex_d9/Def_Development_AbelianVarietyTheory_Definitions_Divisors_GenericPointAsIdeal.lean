-- Prove2me | Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:31:41.133897+00:00
-- url     : https://prove2.me/theorems/f5d9ddbd-37a9-5fc0-b846-1796e1066e4a
-- title:
--   Generic Point As Ideal
-- statement:
--   Definitions and structural lemmas for Generic Point As Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenericPointAsIdeal.lean

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
namespace GlobalTheory.ArInt.Model
def IsConst (L : HermLB (𝟙 (Sp ℤ))) (t : ℝ) : Prop :=
  ∀ i, (∀ x, x ∈ L.B.U i) ∧ ∀ σ y, (L.φ σ).φ i y = 2 * t
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}
def linFun {ι : Type} [Fintype ι] (t : ι → ℝ) : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
  ∑ i, t i • lcoeff ℝ (Finsupp.single i 1)
end GlobalTheory.ArInt.Model


