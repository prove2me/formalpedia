-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUC.GxLe.one_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:13.373404+00:00
-- url     : https://prove2.me/submissions/b82fe20f-68db-4c50-9ea2-c5dd2f13614b

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorus
import Theorems.hex_a1.hex_23.Thm_GlobalTheory_CompanionTheory_PerUC_GxLe_one_var_small
import Theorems.hex_8c.hex_00.Thm_GlobalTheory_CompanionTheory_PerUC_GxLe_one_var_large

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.GxLe
namespace GlobalTheory.CompanionTheory.PerUC.GxLe
theorem _root_.solution (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (r Y : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (hr : 0 < r) (h1 : r ^ 2 / 4 ≤ Y) (h2 : Y ≤ r ^ 2) :
    r ^ (2 * s) * ((1 + |Real.log Y|) / (1 + Y) ^ N) ≤ (51 + 2 / s) * min (r ^ s) (r⁻¹ ^ s) := by
  rcases le_total r 1 with hr1 | hr1
  · exact one_var_small s hs0 r Y N hr hr1 h1 h2
  · exact one_var_large s hs0 hs1 r Y N hN hr1 h1 h2
end GlobalTheory.CompanionTheory.PerUC.GxLe
