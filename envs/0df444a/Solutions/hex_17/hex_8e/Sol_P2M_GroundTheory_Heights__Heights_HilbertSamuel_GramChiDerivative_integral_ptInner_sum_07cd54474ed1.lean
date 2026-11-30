-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_integral_ptInner_sum_07cd54474ed1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:18.453621+00:00
-- url     : https://prove2.me/submissions/7571bf56-3fee-4549-9193-6398e4e6ef1c

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
import Theorems.hex_2a.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_sum_39f8a35dc3fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
theorem _root_.solution (W : Weight L) (dV : SmoothVolume A) {n : ℕ} {ι : Type*} [Fintype ι]
    (f : X → ℂ) (hf : Continuous f) (α β : ι → ℂ) (s : ι → Fin A.n → X → ℂ)
    (hs : ∀ c, s c ∈ L.sections n) :
    ∫ x, f x * ptInner W n (∑ c, α c • s c) (∑ d, β d • s d) x ∂dV.μ =
      ∑ c, ∑ d, α c * conj (β d) * ∫ x, f x * ptInner W n (s c) (s d) x ∂dV.μ := by
  have := dV.isProb
  have hint : ∀ c d, Integrable
      (fun x ↦ f x * (α c * conj (β d) * ptInner W n (s c) (s d) x)) dV.μ :=
    fun c d ↦ (hf.mul (continuous_const.mul (continuous_ptInner W (hs c) (hs d)))).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  simp_rw [ptInner_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hint c d]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_finsetSum _ fun d _ ↦ hint c d]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← integral_const_mul]
  congr 1
  funext x
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
