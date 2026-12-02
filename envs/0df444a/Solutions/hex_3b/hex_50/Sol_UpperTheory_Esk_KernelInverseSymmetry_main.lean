-- Prove2me | solution 1 for UpperTheory.Esk.KernelInverseSymmetry.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:02.953488+00:00
-- url     : https://prove2.me/submissions/e73d9b0c-5ae7-46f4-996a-7dc9b822a46b

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
import Theorems.hex_18.hex_8e.Thm_UpperTheory_Esk_KernelInverseSymmetry_cK_nonneg
import Theorems.hex_49.hex_a7.Thm_UpperTheory_Esk_KernelInverseSymmetry_nrm_pos
import Theorems.hex_90.hex_25.Thm_UpperTheory_Esk_KernelInverseSymmetry_tsum_le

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelInverseSymmetry
theorem _root_.solution (hB1a : B1a) (hB : B1b) (hBc : B1c) (hE0a : E0a) (hKS : KapSum) (hAx : D.Ax)
    (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (p : X I × Gf) :
    (∀ y : D.Y, Summable fun γ : PG F => ‖D.ee ((D.rep y.1)⁻¹ * (D.j γ.out)⁻¹ * p.2) *
      (qq k p.1 (D.act γ.out y.2) * D.J k γ.out y.2)‖) ∧
    Measurable (fun y => D.Kern k y p) ∧ ∃ C, ∀ y, ‖D.Kern k y p‖ ≤ C * nrm k y.2 := by
  obtain ⟨hcount, -, -, -, -, -, hborel, -⟩ := hE0a F I Gf D hAx
  obtain ⟨c₀, hc₀, hmink⟩ := hAx.mink
  obtain ⟨C, hCb⟩ := hKS F I Gf D hAx k hk c₀ hc₀
  obtain ⟨s, hs, hsle⟩ := hmink p.1 (D.rep (xH D p))
  obtain ⟨Bnd, hBnd, hS⟩ : ∃ Bnd : ℝ, 0 ≤ Bnd ∧ ∀ (ω : D.Om) (w : X I),
      ∑' δ : {δ : PG F // δ • (xH D p) = ω},
        ENNReal.ofReal (Kap k w (δ.1 • (zX D p) : D.Xs)) ≤ ENNReal.ofReal Bnd :=
    ⟨max (C * (1 + D.HtY s ((xH D p), p.1))) 0, le_max_right _ _, fun ω w =>
      (hCb ((xH D p), p.1) s hs hsle ω w).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  have hT := fun y => tsum_le D hB hBc hAx k hk p Bnd hS y
  have hfin : ∀ y : D.Y, ∑' γ, ‖T D k p γ y‖ₑ ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hT y)
  have hsumm : ∀ y : D.Y, Summable fun γ => ‖T D k p γ y‖ := fun y => by
    simpa only [toReal_enorm] using ENNReal.summable_toReal (hfin y)
  have hc0 : 0 ≤ cK k / nrm k p.1 := div_nonneg (cK_nonneg k hk) (nrm_pos k p.1).le
  have hbound : ∀ y : D.Y, ∑' γ, ‖T D k p γ y‖ ≤ cK k / nrm k p.1 * Bnd * nrm k y.2 := fun y => by
    have h1 : ∑' γ, ‖T D k p γ y‖ = (∑' γ, ‖T D k p γ y‖ₑ).toReal := by
      rw [ENNReal.tsum_toReal_eq (fun γ => enorm_ne_top)]
      simp only [toReal_enorm]
    rw [h1]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hc0 hBnd) (nrm_pos k y.2).le) ?_
    calc _ ≤ _ := hT y
      _ = ENNReal.ofReal (cK k / nrm k p.1 * Bnd * nrm k y.2) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hc0 (nrm_pos k y.2).le)]
        congr 1
        ring
  refine ⟨hsumm, ?_, ⟨cK k / nrm k p.1 * Bnd, fun y => (norm_tsum_le_tsum_norm (hsumm y)).trans (hbound y)⟩⟩
  haveI := hcount
  haveI := hborel
  obtain ⟨-, -, -, -, -, -, hjc, hqc, -⟩ := hB
  have hgc : ∀ g : GL (Fin 2) ℝ, Continuous fun z : P => g • z := fun g => (hB1a.2.2 g).1
  have hTm : ∀ γ : PG F, Measurable (T D k p γ) := fun γ => by
    have hG : Continuous fun w : D.Xs => qq k p.1 (D.act γ.out w) * D.J k γ.out w := by
      refine Continuous.mul ?_ ?_
      · refine continuous_finsetProd _ fun v _ => ?_
        exact (hqc (k v)).comp (continuous_const.prodMk ((hgc (D.r v γ.out)).comp (continuous_apply v)))
      · exact continuous_finsetProd _ fun v _ => (hjc (k v) (D.r v γ.out)).comp (continuous_apply v)
    exact ((Measurable.of_discrete (f := fun ω : D.Om => D.ee ((D.rep ω)⁻¹ * (D.j γ.out)⁻¹ * p.2))).comp
      measurable_fst).mul (hG.measurable.comp measurable_snd)
  have hlim : Tendsto (fun (s : Finset (PG F)) (y : D.Y) => ∑ γ ∈ s, T D k p γ y) atTop
      (𝓝 fun y => ∑' γ, T D k p γ y) :=
    tendsto_pi_nhds.2 fun y => ((hsumm y).of_norm).hasSum
  exact measurable_of_tendsto_metrizable' atTop (fun s => Finset.measurable_sum s fun γ _ => hTm γ) hlim
end UpperTheory.Esk.KernelInverseSymmetry
