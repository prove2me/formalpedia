-- Prove2me | solution 1 for P2M_GlobalTheory_FlatClosed_sum_sym___mul_eq_zero_1defa47b0475
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:05:03.200576+00:00
-- url     : https://prove2.me/submissions/a367b7aa-cf05-4dfe-8e01-c7f2f28ad0e3

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartFormEquation
import Definitions.hex_58.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannFormClosed
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
namespace GlobalTheory.FlatClosed
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] (y : Fin n → M) (K : Fin n → Fin n → ℂ)
    (hK : ∀ c b, K c b = K b c) :
    ∑ c, ∑ b, K c b • (ExteriorAlgebra.ι ℂ (y c) * ExteriorAlgebra.ι ℂ (y b)) = 0 := by
  set T := ∑ c, ∑ b, K c b • (ExteriorAlgebra.ι ℂ (y c) * ExteriorAlgebra.ι ℂ (y b)) with hT
  have e : T = -T := by
    conv_lhs => rw [hT, Finset.sum_comm]
    rw [hT, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hK b c, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (y b) (y c)), smul_neg]
  have h2 : (2 : ℂ) • T = 0 := by
    rw [two_smul]; nth_rewrite 2 [e]; exact add_neg_cancel T
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
end GlobalTheory.FlatClosed
