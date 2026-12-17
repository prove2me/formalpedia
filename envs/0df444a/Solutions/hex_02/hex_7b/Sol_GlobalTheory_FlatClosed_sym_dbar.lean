-- Prove2me | solution 1 for GlobalTheory.FlatClosed.sym_dbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:09:10.177186+00:00
-- url     : https://prove2.me/submissions/d6e5e053-2839-4c24-877c-f0e253503ab4

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.FlatClosed
variable {n : ℕ}
open Complex
variable {E : Type} [AddCommGroup E] [Module ℂ E] (D : E → E → E → ℝ)
  (hc : ∀ w x y, D w x y + D x y w + D y w x = 0) (ha : ∀ w x y, D w x y = -D w y x)
  (hJ : ∀ w x y, D w (I • x) (I • y) = D w x y) (hK : ∀ w x y, D w (I • x) y = -D w x (I • y))
include hc ha hJ hK
namespace GlobalTheory.FlatClosed
theorem _root_.solution (a b c : E) : D c a b + D (I • c) (I • a) b = D b a c + D (I • b) (I • a) c ∧
    D (I • c) a b - D c (I • a) b = D (I • b) a c - D b (I • a) c :=
  ⟨by linarith [hc c a b, ha b a c, hK (I • c) a b, hK (I • b) a c, ha (I • b) a (I • c), hc (I • c) a (I • b),
      hJ a b c],
    by linarith [hK c a b, hK b a c, hc (I • c) a b, ha b (I • c) a, hc (I • b) a c, ha c (I • b) a, hK a c b,
      ha a (I • c) b]⟩
end GlobalTheory.FlatClosed
