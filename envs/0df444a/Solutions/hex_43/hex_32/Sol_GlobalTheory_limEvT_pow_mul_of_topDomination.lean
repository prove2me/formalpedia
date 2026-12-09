-- Prove2me | solution 1 for GlobalTheory.limEvT_pow_mul_of_topDomination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:03:28.009431+00:00
-- url     : https://prove2.me/submissions/76e86f85-614c-4ff4-a389-763cee030cf4

import Mathlib
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroFormCutoffTendstoOfDensityDominationStatement
import Definitions.hex_2f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TendstoLevelZeroFormCutoffPowMulOfDomination
import Theorems.hex_dc.hex_12.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_fpm
import Theorems.hex_0c.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutBP_inCC_fpm_id
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_0a.hex_2e.Thm_GlobalTheory_T_levelZeroForm_cutoff_tendsto_of_density_domination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
open GlobalTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → NFTopDomAll → ∀ Cb : ℝ, ∃ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A₀ : ℝ) (p₀ : ℕ) (χ : ℝ → ℝ) (Y : Finset ℝ) (N : ℕ), NFHyp Cb Cc p f A₀ p₀ χ N → LimEvT p χ (Formalism.FourierDecayAlt.P.TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀) Y N := by
  intro hX hP hDom Cb
  obtain ⟨C1, h1⟩ := GlobalTheory.T.levelZeroForm_cutoff_tendsto_of_density_domination hX hP Cb
  obtain ⟨C2, h2⟩ := hDom Cb
  refine ⟨max C1 C2, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ Y N hH
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hH
  have hpos : (0 : ℝ) ≤ ((P.r : ℝ) + 1) ^ 4 := by positivity
  have hpos' : (0 : ℝ) ≤ (N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3 := by
    positivity
  have hC1 := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hpos) hpos') a5
  have hC2 := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hpos) hpos') a5
  have hid : B.CkOn ⊤ (B.GV P.k P.r) (fun _ : B.Mat P.k P.r => ContinuousLinearMap.id ℂ Wq) :=
    fun g₀ _ => ⟨Set.univ, fun _ => ContinuousLinearMap.id ℂ Wq, isOpen_univ, trivial,
      contDiffOn_const, fun _ _ _ => rfl⟩
  exact h1 Wp Wq P p _ χ _ N Y a2 a1 (ckOn_fpm p p₀ a3 hid) (inCC_fpm_id p p₀ a4) hC1
    (fun w hw hN => h2 Wp Wq P p f A₀ p₀ χ Y N ⟨a1, a2, a3, a4, hC2, a6⟩ w hw hN)
end GlobalTheory
