-- Prove2me | Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:31:02.178121+00:00
-- url     : https://prove2.me/theorems/58149da5-7594-525e-a50e-fd3775305ed3
-- title:
--   Riemann Form Closed
-- statement:
--   Definitions and structural lemmas for Riemann Form Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannFormClosed.lean

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl riem)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (hermMat eval₂ bas IsType Alt delAt dbarAt dz dzb coefwise)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlatClosed
variable {n : ℕ}
section Sym
open Complex
variable {E : Type} [AddCommGroup E] [Module ℂ E] (D : E → E → E → ℝ)
  (hc : ∀ w x y, D w x y + D x y w + D y w x = 0) (ha : ∀ w x y, D w x y = -D w y x)
  (hJ : ∀ w x y, D w (I • x) (I • y) = D w x y) (hK : ∀ w x y, D w (I • x) y = -D w x (I • y))
include hc ha hJ hK
end Sym
variable {g : ℕ}
end GlobalTheory.FlatClosed


