-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.hm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:30.453532+00:00
-- url     : https://prove2.me/submissions/b0f8365e-1340-428c-80c4-e33fbb4a2b72

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_52.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBoundStatement
import Definitions.hex_03.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBoundStatement
import Definitions.hex_61.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwapStatement
import Definitions.hex_fd.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNegStatement
import Definitions.hex_d7.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorantStatement
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Theorems.hex_f4.hex_d7.Thm_GlobalTheory_CompanionTheory_MajC_L_swp
import Theorems.hex_4b.hex_84.Thm_GlobalTheory_CompanionTheory_MajC_L_measgm
import Theorems.hex_db.hex_01.Thm_GlobalTheory_T_lintegral_majorant_le_pow_neg
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_T_majorant_le_sum_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC
namespace GlobalTheory.CompanionTheory.MajC
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) (m : ℕ) (h3 : 3 ≤ m) (hm2 : 2 * ε ≤ m) (K : ℝ) (hK : 0 ≤ K)
    (hk : ∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern ε T₀ z) ≤ ENNReal.ofReal K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 * m ≤ N → ∀ β : ℝ, 0 < β →
      ∫⁻ h : M22, ENNReal.ofReal (hm ε N β h) ≤ ENNReal.ofReal (C * β ^ (-ε)) := by
  obtain ⟨C, hC, hg⟩ := GlobalTheory.T.lintegral_majorant_le_pow_neg ε K m hε hK hk h3 hm2
  refine ⟨2 * C, by positivity, fun N hN β hβ => ?_⟩
  have hg0 : ∀ h, 0 ≤ gm ε β m h := by
    intro h
    unfold gm
    split_ifs
    · unfold kern
      positivity
    · exact le_rfl
  have hmeas : Measurable (gm ε β m) := L_measgm ε β m
  calc ∫⁻ h : M22, ENNReal.ofReal (hm ε N β h)
      ≤ ∫⁻ h : M22, (ENNReal.ofReal (gm ε β m h) + ENNReal.ofReal (gm ε β m (swp h))) := by
        refine lintegral_mono fun h => ?_
        rw [← ENNReal.ofReal_add (hg0 _) (hg0 _)]
        exact ENNReal.ofReal_le_ofReal (GlobalTheory.T.majorant_le_sum_swap ε β m N hε hβ hm2 hN h)
    _ = (∫⁻ h : M22, ENNReal.ofReal (gm ε β m h)) + ∫⁻ h : M22, ENNReal.ofReal (gm ε β m (swp h)) :=
        lintegral_add_left hmeas.ennreal_ofReal _
    _ = (∫⁻ h : M22, ENNReal.ofReal (gm ε β m h)) + ∫⁻ h : M22, ENNReal.ofReal (gm ε β m h) := by
        rw [L_swp (fun h => ENNReal.ofReal (gm ε β m h))]
    _ ≤ ENNReal.ofReal (C * β ^ (-ε)) + ENNReal.ofReal (C * β ^ (-ε)) := add_le_add (hg β hβ) (hg β hβ)
    _ = ENNReal.ofReal (2 * C * β ^ (-ε)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
end GlobalTheory.CompanionTheory.MajC
