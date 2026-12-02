-- Prove2me | solution 1 for GlobalTheory.FJZero.exists_expo_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:06:26.6882+00:00
-- url     : https://prove2.me/submissions/ded26ed6-3c70-4216-b4cd-633c3a00c547

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Theorems.hex_65.hex_e9.Thm_GlobalTheory_FJZero_expo_eq
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField Complex MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.FD
open scoped Pointwise
open GlobalTheory GlobalTheory.FJZero
variable {Ψ : Type} [Fintype Ψ]
namespace GlobalTheory.FJZero
theorem _root_.solution {ι : Type*} [Countable ι] (ν : ι → Ψ → ℝ) :
    ∃ v : Ψ → ℝ, ∀ i, ν i ≠ 0 → expo (ν i) v ≠ 1 := by
  let φ : ι → (Ψ → ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun p => ∑ τ, ν i τ * p τ
      map_add' := fun p q => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c p => by simp [Finset.mul_sum, mul_left_comm] }
  have h1 : ∀ i, ∀ᵐ v : Ψ → ℝ, ν i ≠ 0 → φ i v ≠ 0 := by
    intro i
    by_cases hi : ν i = 0
    · exact Eventually.of_forall fun v h => absurd hi h
    have hne : LinearMap.ker (φ i) ≠ ⊤ := by
      intro htop
      have h0 : φ i (ν i) = 0 := by
        rw [← LinearMap.mem_ker, htop]
        exact Submodule.mem_top
      apply hi
      have hsq : ∑ τ, ν i τ ^ 2 = 0 := by simpa [φ, sq] using h0
      funext τ
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => sq_nonneg (ν i τ))).mp hsq τ
        (Finset.mem_univ τ)
      simpa using this
    have h0 := Measure.addHaar_submodule (volume : Measure (Ψ → ℝ)) _ hne
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with v hv _
    exact hv
  obtain ⟨v0, hv0⟩ := (ae_all_iff.mpr h1).exists
  have hc : (Set.range fun p : ι × ℤ => (p.2 : ℝ) / (2 * φ p.1 v0)).Countable :=
    Set.countable_range _
  obtain ⟨u, hu⟩ := hc.dense_compl ℝ |>.nonempty
  refine ⟨u • v0, fun i hi h => hu ?_⟩
  rw [expo_eq, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨(i, k), ?_⟩
  have hφ := hv0 i hi
  have e : (∑ τ, ν i τ * (u • v0) τ) = u * φ i v0 := by
    simp [φ, Finset.mul_sum, mul_left_comm]
  rw [e] at hk
  have hk' : (4 * Real.pi * (u * φ i v0) : ℝ) = k * (2 * Real.pi) := by
    have h2 : (((4 * Real.pi * (u * φ i v0) : ℝ) : ℂ)) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ I_ne_zero
      rw [hk]
      push_cast
      ring
    exact_mod_cast h2
  have hpi := Real.pi_pos
  show (k : ℝ) / (2 * φ i v0) = u
  rw [div_eq_iff (mul_ne_zero two_ne_zero hφ)]
  apply mul_right_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity)
  rw [← hk']
  ring
end GlobalTheory.FJZero
