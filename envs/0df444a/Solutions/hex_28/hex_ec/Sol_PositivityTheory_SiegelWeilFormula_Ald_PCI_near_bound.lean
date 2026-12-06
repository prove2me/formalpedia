-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.PCI.near_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:22:02.389148+00:00
-- url     : https://prove2.me/submissions/c388f333-1c0f-40d2-ade9-85df812a0768

import Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
import Theorems.hex_86.hex_f0.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_PCI_contDiff___966dfe52906f
import Theorems.hex_2d.hex_cc.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_iteratedFDeriv_integral
import Theorems.hex_73.hex_2b.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_norm_le_max_Ain
import Theorems.hex_33.hex_60.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_norm_pder_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']
theorem solution (h : SchwartzMap (κ' ⊕ κ'' → W) ℂ) {R : ℝ} (hR : 0 ≤ R) (k m : ℕ) (x : κ' ⊕ κ'' → W)
    (hx : ‖x ∘ Sum.inr‖ ≤ R) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y => ∫ s in Ioc (0 : ℝ) 1, h (Ain s y)) x‖ ≤
      SchwartzMap.seminorm ℝ k m h + R ^ k * SchwartzMap.seminorm ℝ 0 m h := by
  have hc : ContDiff ℝ ∞ (fun p : (κ' ⊕ κ'' → W) × ℝ => h (Ain p.2 p.1)) := contDiff_Θ h
  rw [show iteratedFDeriv ℝ m (fun y => ∫ s in Ioc (0 : ℝ) 1, h (Ain s y)) x
      = ∫ s in Ioc (0 : ℝ) 1, pder m (fun p : (κ' ⊕ κ'' → W) × ℝ => h (Ain p.2 p.1)) (x, s)
      from iteratedFDeriv_integral hc m x]
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖(‖x‖ ^ k) • pder m (fun p : (κ' ⊕ κ'' → W) × ℝ => h (Ain p.2 p.1)) (x, s)‖ ≤
        SchwartzMap.seminorm ℝ k m h + R ^ k * SchwartzMap.seminorm ℝ 0 m h := by
    intro s hs
    have hs' : |s| ≤ 1 := by
      rw [abs_of_pos hs.1]
      exact hs.2
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_pder_le h m x hs'
    have h2 := norm_le_max_Ain s x
    have hA := SchwartzMap.le_seminorm ℝ k m h (Ain s x)
    have hB := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ h m (Ain s x)
    have hxk : ‖x‖ ^ k ≤ ‖Ain s x‖ ^ k + R ^ k := by
      rcases le_total ‖Ain s x‖ ‖x ∘ Sum.inr‖ with hle | hle
      · rw [max_eq_right hle] at h2
        have : ‖x‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg _) (h2.trans hx) k
        linarith [pow_nonneg (norm_nonneg (Ain s x)) k]
      · rw [max_eq_left hle] at h2
        have : ‖x‖ ^ k ≤ ‖Ain s x‖ ^ k := pow_le_pow_left₀ (norm_nonneg _) h2 k
        linarith [pow_nonneg hR k]
    calc ‖x‖ ^ k * ‖pder m (fun p : (κ' ⊕ κ'' → W) × ℝ => h (Ain p.2 p.1)) (x, s)‖
        ≤ (‖Ain s x‖ ^ k + R ^ k) * ‖iteratedFDeriv ℝ m h (Ain s x)‖ :=
          mul_le_mul hxk h1 (norm_nonneg _) (by positivity)
      _ = ‖Ain s x‖ ^ k * ‖iteratedFDeriv ℝ m h (Ain s x)‖ +
            R ^ k * ‖iteratedFDeriv ℝ m h (Ain s x)‖ := by ring
      _ ≤ _ := add_le_add hA (mul_le_mul_of_nonneg_left hB (by positivity))
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hpt
  rw [integral_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at hI
  simpa using hI
