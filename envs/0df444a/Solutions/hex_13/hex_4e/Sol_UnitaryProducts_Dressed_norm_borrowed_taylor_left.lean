-- Prove2me | solution 1 for UnitaryProducts.Dressed.norm_borrowed_taylor_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:06.16977+00:00
-- url     : https://prove2.me/submissions/7d1b68ba-644a-4b81-ba5d-445bc6315e9a

module
public import Mathlib
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Theorems.hex_b9.hex_4d.Thm_UnitaryProducts_integral_affine
public import Theorems.hex_d2.hex_9d.Thm_UnitaryProducts_norm_sub_le_integral_off_countable


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
namespace Dressed
theorem _root_.solution {K Kd : ℝ → 𝕄} {A B a b c M : ℝ}
    (hder : ∀ t ∈ Icc A B, HasDerivWithinAt K (Kd t) (Icc A B) t)
    (hlip : ∀ s ∈ Icc A B, ∀ t ∈ Icc A B, ‖Kd t - Kd s‖ ≤ M * |t - s|)
    (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) (hc : c ∈ Icc A B)
    (hab : a ≤ b) (hca : c ≤ a) :
    ‖K b-K a-(b-a) • Kd c‖ ≤ M*((b-c)*(b-a)-(b-a)^2/2) := by
  have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc ha.1 hb.2
  let F : ℝ → 𝕄 := fun t ↦ K t-(t-a) • Kd c
  have hd t (ht : t ∈ Icc a b) : HasDerivWithinAt F (Kd t-Kd c) (Icc a b) t := by
    have hd0 := ((hder t (hsub ht)).mono hsub).sub
      (((hasDerivAt_id t).sub_const a).smul_const (Kd c)).hasDerivWithinAt
    exact (hd0.congr (fun y _ ↦ by simp [F]) (by simp [F])).congr_deriv (by simp)
  have hFc : ContinuousOn F (Icc a b) := fun t ht ↦ (hd t ht).continuousWithinAt
  have hnorm := norm_sub_le_integral_off_countable ∅ countable_empty hab hFc
    (fun t ht _ ↦ ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1
      ht.2)).differentiableAt)
    (B := fun t ↦ M*(t-c)) (fun t ht _ ↦ by
      rw [((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
      have h := hlip c hc t (hsub (Ioo_subset_Icc_self ht))
      rw [abs_of_nonneg (sub_nonneg.mpr (hca.trans ht.1.le))] at h
      exact h.trans_eq (by ring))
    ((by fun_prop : Continuous fun t:ℝ ↦ M*(t-c)).intervalIntegrable _ _)
  have he : (∫ t in a..b, M*(t-c)) = M*((b-c)*(b-a)-(b-a)^2/2) := by
    rw [show (fun t:ℝ ↦ M*(t-c)) = fun t ↦ M*(t-a)+M*(a-c) by funext t; ring, integral_affine]
    ring
  simp only [F, sub_self, zero_smul, sub_zero, he] at hnorm
  rwa [sub_right_comm] at hnorm
end Dressed
end UnitaryProducts
