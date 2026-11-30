-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.norm_tm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:51:54.738924+00:00
-- url     : https://prove2.me/submissions/170956fe-ddfd-40e7-a7e3-763b004abbb5

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_60.hex_7b.Thm_UpperTheory_Esk_KernelLevelTransform_norm_ee_le
import Theorems.hex_d7.hex_37.Thm_UpperTheory_Esk_KernelLevelTransform_tm_supp
import Theorems.hex_93.hex_42.Thm_UpperTheory_Esk_KernelLevelTransform_nrm_pos
import Theorems.hex_80.hex_a4.Thm_UpperTheory_Esk_KernelLevelTransform_norm_qJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hD : D.Ax) (hB : B1b) (k : I → ℕ) (hk : ∀ v, 1 ≤ k v) (y : D.Y) (γ : PG F) (z : X I) (x : Gf) :
    ‖tm D k y.1 y.2 (z, x) γ.out‖ ≤ {δ : PG F | δ • y.1 = ((x : Gf) : Gf ⧸ D.H)}.indicator (fun δ => Kap k z (D.act δ.out y.2)) γ *
      (cst k * nrm k y.2 / nrm k z) := by
  by_cases hγ : γ • y.1 = ((x : Gf) : Gf ⧸ D.H)
  · have hγm : γ ∈ {δ : PG F | δ • y.1 = ((x : Gf) : Gf ⧸ D.H)} := hγ
    rw [Set.indicator_of_mem hγm]
    have hq := norm_qJ D hB k hk γ.out z y.2
    have hn := nrm_pos k z
    unfold tm
    rw [norm_mul]
    calc ‖D.ee ((D.rep y.1)⁻¹ * (D.j γ.out)⁻¹ * x)‖ * ‖qq k z (D.act γ.out y.2) * D.J k γ.out y.2‖
          ≤ 1 * ‖qq k z (D.act γ.out y.2) * D.J k γ.out y.2‖ :=
          mul_le_mul_of_nonneg_right (norm_ee_le D hD _) (norm_nonneg _)
      _ = _ := by rw [one_mul, eq_div_of_mul_eq hn.ne' hq]; ring
  · rw [tm_supp D k y.1 y.2 γ z x hγ]
    simp [Set.indicator_apply, hγ]
end UpperTheory.Esk.KernelLevelTransform
