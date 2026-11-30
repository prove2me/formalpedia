-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_maDensity_snoc_tensor_802c18b2ed89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:05:22.517754+00:00
-- url     : https://prove2.me/submissions/358f1145-2960-4ac8-8ce4-3afa09d316b2

import Mathlib
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_3d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsWellDefined
import Definitions.hex_83.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRSlotAdd
import Theorems.hex_7f.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Inter_contDiffAt_log_metric_a11df366d392
import Theorems.hex_30.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Inter_cxHessian_pot_snoc_1ce7e36a8e4b
import Theorems.hex_88.hex_79.Thm_ReciprocityTheory_AnForm_A_mdisc_update_add
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_b9.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaamix_cxHessian_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
theorem _root_.solution {n : ℕ} (L : Fin n → HermLine ι) {A C : HermLine ι}
    (hA : IsSmoothHerm A) (hC : IsSmoothHerm C) {γ : (Fin (n + 1) → ℂ) → (Σ k, ι k) → ℂ}
    {y : Fin (n + 1) → ℂ}
    (hγ : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℂ γ y' ∧ ∀ k, ∃ i, γ y' ⟨k, i⟩ ≠ 0) :
    maDensity (fun j y' => pot (Fin.snoc L (A.tensor C)) j (γ y')) y =
      maDensity (fun j y' => pot (Fin.snoc L A) j (γ y')) y +
        maDensity (fun j y' => pot (Fin.snoc L C) j (γ y')) y := by
  have hev := hγ.eventually_nhds
  have ha : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 2 (fun y'' => Real.log (A.h (γ y''))) y' := by
    filter_upwards [hev] with y' hy'
    exact contDiffAt_log_metric hA (hy'.mono fun _ h => h.1) hy'.self_of_nhds.2
  have hc : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 2 (fun y'' => Real.log (C.h (γ y''))) y' := by
    filter_upwards [hev] with y' hy'
    exact contDiffAt_log_metric hC (hy'.mono fun _ h => h.1) hy'.self_of_nhds.2
  have hψ : (fun y' => Real.log ((A.tensor C).h (γ y'))) =ᶠ[𝓝 y]
      fun y' => 1 * Real.log (A.h (γ y')) + 1 * Real.log (C.h (γ y')) := by
    filter_upwards [hγ] with y' hy'
    rw [one_mul, one_mul]
    exact Real.log_mul (A.pos _ hy'.2).ne' (C.pos _ hy'.2).ne'
  have hH := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gaamix_cxHessian_comb 1 1 ha hc hψ
  simp only [Complex.ofReal_one, one_smul] at hH
  unfold maDensity
  rw [cxHessian_pot_snoc L A (A.tensor C), cxHessian_pot_snoc L A C, hH]
  have hm := ReciprocityTheory.AnForm.A.mdisc_update_add
    (fun k => cxHessian (fun y' => pot (Fin.snoc L A) k (γ y')) y) (Fin.last n)
    (cxHessian (fun y' => Real.log (A.h (γ y'))) y) (cxHessian (fun y' => Real.log (C.h (γ y'))) y)
  change mixedDisc _ = mixedDisc _ + mixedDisc _ at hm
  rw [← cxHessian_pot_snoc L A A γ y] at hm
  rw [hm, Complex.add_re, mul_add]
end GroundTheory.Heights₂.Heights.Inter
