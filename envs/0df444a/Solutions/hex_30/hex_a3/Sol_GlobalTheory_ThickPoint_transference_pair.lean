-- Prove2me | solution 1 for GlobalTheory.ThickPoint.transference_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:40:55.229591+00:00
-- url     : https://prove2.me/submissions/06cecac4-4ef5-46ab-9ede-de911fa4316e

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_a4.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOperators
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_9a.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_ScaledBoundInequality
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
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
import Theorems.hex_b7.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_T0_transference_dual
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



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Module Submodule
open scoped nonZeroDivisors
open GlobalTheory
open GlobalTheory.ThickPoint
variable {W : Type} [AddCommGroup W] [Module ℝ W]
variable {V : Type} [AddCommGroup V] [Module ℚ V]
open NumberField Module Submodule
open scoped nonZeroDivisors
variable {W : Type} [AddCommGroup W] [Module ℝ W]
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.ThickPoint
namespace _root_.GlobalTheory.ThickPoint
theorem _root_.solution {M : ℕ} (b : Basis (Fin M) ℚ V)
    (B : LinearMap.BilinForm ℚ V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (φ ψ : V →+ EuclideanSpace ℝ (Fin M)) (hφ : ∀ x y, inner ℝ (φ x) (ψ y) = (B x y : ℝ))
    (lam : ℝ) (hlam : 0 < lam)
    (hmin : ∀ u, u ≠ 0 → (∀ j, ∃ k : ℤ, B u (b j) = k) → lam ^ 2 ≤ ‖ψ u‖ ^ 2) :
    ∃ v : Fin M → V, (∀ i, v i ∈ span ℤ (Set.range b)) ∧ LinearIndependent ℚ v ∧
      ∀ i, ‖φ (v i)‖ ^ 2 ≤ ((M : ℝ) ^ 2 / lam) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set d := B.dualBasis hn b with hd
  have hpair : ∀ i j, inner ℝ (φ (b i)) (ψ (d j)) = if i = j then 1 else 0 := by
    intro i j
    rw [hφ, hd, LinearMap.BilinForm.apply_dualBasis_right hn hs]
    split_ifs <;> simp
  have hli : LinearIndependent ℝ (fun j => ψ (d j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun z => inner ℝ (φ (b i)) z) hg
    simpa [inner_sum, inner_smul_right, hpair] using h
  let c : Basis (Fin M) ℝ (EuclideanSpace ℝ (Fin M)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hc : ∀ j, c j = ψ (d j) := fun j => by simp [c]
  have hlat : ∀ x ∈ span ℤ (Set.range c), x ≠ 0 → lam ≤ ‖x‖ := by
    intro x hx hx0
    obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    set u : V := ∑ j, m j • d j with hu
    have hψu : ψ u = ∑ j, m j • c j := by simp [hu, map_sum, map_zsmul, hc]
    have hu0 : u ≠ 0 := fun h => hx0 (by rw [← hψu, h, map_zero])
    have hint : ∀ j, ∃ k : ℤ, B u (b j) = k := fun j => ⟨m j, by
      simp [hu, map_sum, map_zsmul, LinearMap.sum_apply, hd,
        LinearMap.BilinForm.apply_dualBasis_left]⟩
    have h := hmin u hu0 hint
    rw [hψu] at h
    nlinarith [norm_nonneg (∑ j, m j • c j)]
  obtain ⟨y, hyli, hyint, hyle⟩ := _root_.ReciprocityTheory.ChartRestriction.G.T0.transference_dual c lam hlam hlat
  choose m hm using hyint
  have hφv : ∀ i, φ (∑ j, m i j • b j) = y i := by
    intro i
    refine InnerProductSpace.ext_inner_right_basis c fun j => ?_
    rw [hm i j, hc j, map_sum, sum_inner]
    simp [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, hpair]
  refine ⟨fun i => ∑ j, m i j • b j, fun i => ?_, ?_, fun i => ?_⟩
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ∑ j, (g j : ℝ) • y j = 0 := by
      rw [← map_zero φ, ← hg, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hφv j, ← map_ratCast_smul φ ℚ ℝ (g j)]
      simp
    exact_mod_cast (Fintype.linearIndependent_iff.mp hyli) _ h1 i
  · rw [hφv]
    exact pow_le_pow_left₀ (norm_nonneg _) (hyle i) 2
end _root_.GlobalTheory.ThickPoint
end GlobalTheory.ThickPoint
