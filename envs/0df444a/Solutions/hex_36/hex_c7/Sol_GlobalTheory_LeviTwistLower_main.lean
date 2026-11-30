-- Prove2me | solution 1 for GlobalTheory.LeviTwistLower.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:18:57.327295+00:00
-- url     : https://prove2.me/submissions/33334d5a-7577-4e13-94d0-a28db05305d1

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_55.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormTwistedWeightLowerBound
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_60.hex_f8.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_ckR
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain
import Theorems.hex_d9.hex_53.Thm_ReciprocityTheory_L2DbarEstimates_db_comp_real
import Theorems.hex_bb.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_db_ofReal
import Theorems.hex_24.hex_65.Thm_ReciprocityTheory_L2DbarEstimates_levi_add
import Theorems.hex_73.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_levi_const_mul
import Theorems.hex_ce.hex_eb.Thm_ReciprocityTheory_L2DbarEstimates_smoothR_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.LeviTwistLower
namespace GlobalTheory.LeviTwistLower
theorem _root_.solution : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M], ∀ (z : M → V n) (φ ψ : M → ℝ) (δ : ℝ) (κ : ℝ → ℝ), IsLocalHomeomorph z → SmoothR n z φ → SmoothR n z ψ → (∀ x, ψ x ≤ 0) → 0 < δ → ContDiff ℝ ∞ κ → (∀ t, t ≤ 0 → 0 ≤ deriv κ t ∧ deriv κ t ≤ 1) → (∀ α ∈ Set.Icc (1 : ℝ) (1 + δ), LeviNonneg n z (fun x => φ x + α * ψ x)) → SmoothR n z (fun x => κ (δ * ψ x)) ∧ ∀ (x : M) (ξ : Fin n → ℂ), dbarDot n z (fun y => ((κ (δ * ψ y) : ℝ) : ℂ)) x ξ = ((deriv κ (δ * ψ x) * δ : ℝ) : ℂ) * dbarDot n z (fun y => (ψ y : ℂ)) x ξ ∧ deriv (deriv κ) (δ * ψ x) * (δ ^ 2 * ‖dbarDot n z (fun y => (ψ y : ℂ)) x ξ‖ ^ 2) ≤ (Levi n z (fun y => (φ y + ψ y) + κ (δ * ψ y)) x ξ).re := by
  intro n M _ _ _ _ _ z φ ψ δ κ hz hφ hψ hψ0 hδ hκ hκ' hL
  obtain ⟨hκd, hκ1⟩ := contDiff_infty_iff_deriv.1 hκ
  have hκdd : Differentiable ℝ (deriv κ) := (contDiff_infty_iff_deriv.1 hκ1).1
  set k : ℝ → ℝ := fun t => κ (δ * t) with hkdef
  have hk : ContDiff ℝ ∞ k := hκ.comp (contDiff_const.mul contDiff_id)
  have hD : ∀ t, HasDerivAt k (deriv κ (δ * t) * δ) t := by
    intro t
    have h := (hκd (δ * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul δ)
    simpa [hkdef, Function.comp_def] using h
  have hDk : deriv k = fun t => deriv κ (δ * t) * δ := funext fun t => (hD t).deriv
  have hDD : ∀ t, deriv (deriv k) t = deriv (deriv κ) (δ * t) * δ ^ 2 := by
    intro t
    rw [hDk]
    have h := ((hκdd (δ * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul δ)).mul_const δ
    exact h.deriv.trans (by ring)
  have hks : SmoothR n z (fun x => κ (δ * ψ x)) := SmoothR.comp n z k hk ψ hψ
  refine ⟨hks, fun x ξ => ⟨?_, ?_⟩⟩
  · unfold dbarDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := db_comp_real n z k hk ψ (SmoothR.ckR n z 1 _ hψ) j x
    rw [(hD (ψ x)).deriv] at this
    change db n z j (fun y => ((k (ψ y) : ℝ) : ℂ)) x * _ = _
    rw [this]; ring
  · have hC := chain n M z hz k ψ (contDiff_infty.1 hk 2) hψ x ξ
    rw [(hD (ψ x)).deriv, hDD (ψ x)] at hC
    have hnorm : ‖dbarDot n z (fun y => (ψ y : ℂ)) x ξ‖ = ‖dDot n z (fun y => (ψ y : ℂ)) x ξ‖ := by
      have : dbarDot n z (fun y => (ψ y : ℂ)) x ξ = (starRingEnd ℂ) (dDot n z (fun y => (ψ y : ℂ)) x ξ) := by
        unfold dbarDot dDot
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [db_ofReal n z ψ j x, map_mul]
      rw [this, Complex.norm_conj]
    have hsum : Levi n z (fun y => (φ y + ψ y) + κ (δ * ψ y)) x ξ =
        Levi n z φ x ξ + Levi n z ψ x ξ + Levi n z (fun y => k (ψ y)) x ξ := by
      rw [levi_add n z (fun y => φ y + ψ y) (fun y => κ (δ * ψ y))
        (SmoothR.ckR n z 2 _ (SmoothR.add n z _ _ hφ hψ)) (SmoothR.ckR n z 2 _ hks) x ξ,
        levi_add n z φ ψ (SmoothR.ckR n z 2 _ hφ) (SmoothR.ckR n z 2 _ hψ) x ξ]
    set α : ℝ := 1 + δ * deriv κ (δ * ψ x) with hα
    have hmem : α ∈ Set.Icc (1 : ℝ) (1 + δ) := by
      obtain ⟨h0, h1⟩ := hκ' (δ * ψ x) (mul_nonpos_of_nonneg_of_nonpos hδ.le (hψ0 x))
      constructor
      · nlinarith
      · nlinarith
    have hnn := hL α hmem x ξ
    rw [levi_add n z φ (fun y => α * ψ y) (SmoothR.ckR n z 2 _ hφ)
      (SmoothR.ckR n z 2 _ (SmoothR.mul n z _ _ (smoothR_const n z α) hψ)) x ξ,
      levi_const_mul n z α ψ (SmoothR.ckR n z 2 _ hψ) x ξ] at hnn
    rw [hsum, hC, hnorm]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hnn ⊢
    rw [hα] at hnn
    nlinarith
end GlobalTheory.LeviTwistLower
